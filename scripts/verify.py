"""Reproduce a released proof tree in a new, private work directory."""
import argparse
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formalization"
sys.path.insert(0, str(FORMAL))
import audit
import rebuild
import setup as pinned

PY = [sys.executable, "-B", "-X", "utf8"]
PY_VERSION = (3, 12, 10)
NUMERIC_REV = "3389797a4aac8ed1c65e93c864cfa2305b65359a"
# Sorted "sha256  basename\n" for all 1,126 public Lean sources, lakefile.toml and AXIOMS.txt at v1.1.0.
PROOF_HASH = "27fbe6feeffb7f0de5cd6ed703db4443f9caa173a853e16e72b3ef7ccedf1b1b"
TOOLCHAINS = {
    "Linux": ("linux.tar.zst", "ceb3a3f844f7aebf63245e2b51c28d5b0ed38942c19f93cf3febd520302160bd"),
    "Windows": ("windows.zip", "faa0a8213ec81035d1ff3745d6d28e55b9d80de63fb9cd33380cd51b23cfc1aa"),
}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read_pins():
    path = FORMAL / "upstream-inputs.sha256"
    if sha(path) != "40cbed2bc15d62aed768c79aa7fbee1861c3e06fcef27c2837f23c061a607c82":
        raise ValueError("Lean input inventory differs from the audited upstream revision")
    pins = {name: digest for digest, name in (line.split("  ") for line in path.read_text("ascii").splitlines())}
    pins["AlternatingMoments.lean"] = "5ba7964c345fa00d2cca2d1d94066ebf149907b9afb745b0d9c68cb7805a1cfc"
    return pins


def proof_inventory(root):
    pins = read_pins()
    files = {p.name for p in root.glob("*.lean")} - pins.keys()
    files.update(["lakefile.toml", "AXIOMS.txt"])
    expected = hashlib.sha256()
    for name in sorted(files):
        expected.update(f"{sha(root / name)}  {name}\n".encode())
    if expected.hexdigest() != PROOF_HASH or len(files) != 1128:
        raise ValueError("Project proof sources/configuration differ from the v1.1.0 release")
    return sorted(files)


def frozen_inventory():
    study = ROOT / "study"
    manifest = study / "SHA256SUMS.txt"
    if sha(manifest) != "830588950b3d27264451483b2d3fb176110e9e912b5a4aca1a844446acf6a93b":
        raise ValueError("Frozen study manifest differs from the audited revision")
    names = set()
    for line in manifest.read_text("utf-8").splitlines():
        digest, name = line.split("  ")
        path = (study / name).resolve()
        if name in names or not path.is_relative_to(study.resolve()) or sha(path) != digest:
            raise ValueError(f"Frozen study mismatch: {name}")
        names.add(name)
    if len(names) != 72:
        raise ValueError("Incomplete frozen study inventory")


def copy_inputs(work):
    project = work / "source"
    formal = project / "formalization"
    formal.mkdir(parents=True)
    names = proof_inventory(FORMAL)
    names.extend(p.name for p in FORMAL.glob("*.py"))
    names.append("upstream-inputs.sha256")
    for name in names:
        shutil.copy2(FORMAL / name, formal / name)
    shutil.copytree(FORMAL / "certificates", formal / "certificates")
    study = ROOT / "study"
    names = [line.split("  ")[1] for line in (study / "SHA256SUMS.txt").read_text("utf-8").splitlines()]
    for name in [*names, "SHA256SUMS.txt"]:
        dest = project / "study" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(study / name, dest)
    scripts = project / "scripts"
    scripts.mkdir()
    shutil.copy2(ROOT / "scripts/generate_root_witnesses.py", scripts)
    return project / "formalization"


def require_pins(root):
    for name, digest in read_pins().items():
        if sha(root / name) != digest:
            raise ValueError(f"Materialized input differs from its upstream pin: {name}")


def run(cmd, cwd, env, log):
    """Keep a diagnostic transcript on disk, without loading long build streams into RAM."""
    with log.open("wb") as output:
        p = subprocess.run(list(map(str, cmd)), cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
    if p.returncode:
        with log.open("rb") as tail:
            tail.seek(max(0, log.stat().st_size - 1800))
            print(tail.read().decode("utf-8", errors="replace"), file=sys.stderr)
        raise ValueError(f"{log.stem} exited {p.returncode}; see {log.name}")


def new_environment():
    env = dict(os.environ)
    for key in list(env):
        if (key.startswith(("LEAN_", "LAKE_", "MATHLIB_")) or key in
                {"PYTHONOPTIMIZE", "PYTHONPATH", "PYTHONHOME", "ELAN_TOOLCHAIN", "TAR_OPTIONS"}):
            env.pop(key)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", LEAN_NUM_THREADS="1")
    return env


class Verification:
    def __init__(self, args):
        self.args = args
        self.work = args.work_dir
        self.env = new_environment()
        self.record = {
            "schema": 1, "tier": args.tier, "status": "running", "jobs": args.jobs,
            "utc_started": datetime.now(timezone.utc).isoformat(),
            "platform": platform.platform(), "architecture": platform.machine(),
            "cpu_threads_visible": os.cpu_count(), "python": platform.python_version(),
            "disk_free_initial_bytes": shutil.disk_usage(self.work).free,
            "project_cache_requested": bool(args.project_cache),
            "package_cache_requested": bool(args.packages),
            "project_modules_confirmed_built_from_source": 0,
            "central_lean_audit_executed": False,
            "certificate_regeneration_completed": False,
            "paper_numerics_completed": False,
            "stages": [],
        }
        self.save()

    def save(self):
        path = self.work / "report.json"
        tmp = self.work / "report.tmp"
        tmp.write_text(json.dumps(self.record, indent=2, ensure_ascii=False) + "\n", "utf-8")
        tmp.replace(path)

    @contextlib.contextmanager
    def stage(self, name):
        start = time.monotonic()
        item = {"name": name, "status": "running"}
        self.record["stages"].append(item)
        self.save()
        print(name, flush=True)
        try:
            yield
        except BaseException:
            item["status"] = "failed"
            raise
        else:
            item["status"] = "passed"
        finally:
            item["elapsed_s"] = round(time.monotonic() - start, 3)
            self.save()

    def command(self, name, cmd, cwd, env=None):
        run(cmd, cwd, self.env if env is None else env, self.work / (name + ".log"))

    def execute(self):
        args = self.args
        with self.stage("release-inputs"):
            if platform.python_implementation() != "CPython" or sys.version_info[:3] != PY_VERSION or not __debug__:
                raise ValueError("Use CPython 3.12.10 with assertions enabled")
            proof_inventory(FORMAL)
            frozen_inventory()
            audit.central(FORMAL, (FORMAL / "AXIOMS.txt").read_text("utf-8"))
            self.record["v110_proof_tree_sha256"] = PROOF_HASH
            if (ROOT / ".git").exists():
                for key, cmd in (("source_commit", ["git", "rev-parse", "HEAD"]),
                                 ("source_status", ["git", "status", "--porcelain"])):
                    result = subprocess.check_output(cmd, cwd=ROOT, encoding="utf-8").strip()
                    self.record[key] = result if key == "source_commit" else ("modified" if result else "clean")
            else:
                self.record["source_status"] = "source archive without Git metadata"

        with self.stage("representative-numerical-certificates"):
            self.command("root-inputs", PY + [ROOT / "scripts/generate_root_witnesses.py", "--check"], ROOT)
            self.command("width-inputs", PY + [FORMAL / "CertTreeWidthSamples.py", "--check"], ROOT)
            expected = (ROOT / "study/logs/certificates.txt").read_text("utf-8")
            for program in ("verify_six_site_width_band", "verify_six_site_s22", "verify_six_site_s22_block_atlas"):
                self.command(program, PY + [ROOT / "study/code" / (program + ".py")], ROOT)
                reference = expected.split(f"Running {program}.py\n", 1)[1].split("\nRunning ", 1)[0]
                if (self.work / (program + ".log")).read_text("utf-8").strip() != reference.strip():
                    raise ValueError(f"{program} differs from the frozen transcript")
            self.record["python_certificates_replayed"] = {
                "T5": "7.99 <= s <= 8.01, 1/10 <= h < 1/6, off-face exclusion; endpoint follows by feasibility",
                "T6": "packed-face comparison and 12 contact words, 5638 atlas nodes, 6 local leaves",
            }
        if args.tier == "quick" and not (args.project_cache or args.lean_smoke):
            return

        with self.stage("isolated-proof-workspace"):
            root = copy_inputs(self.work)
            proof_inventory(root)
            upstream = args.upstream_git
            if args.project_cache:
                cache = args.project_cache
                proof_inventory(cache)
                require_pins(cache)
                for name in read_pins():
                    shutil.copy2(cache / name, root / name)
                shutil.copytree(cache / ".lake", root / ".lake")
            else:
                if not upstream:
                    upstream = self.work / "upstream.git"
                    self.command("upstream-init", ["git", "init", "--bare", upstream], self.work)
                    revisions = [pinned.UPSTREAM] if args.lean_smoke else [pinned.UPSTREAM, NUMERIC_REV]
                    self.command("upstream-fetch", ["git", "-C", upstream, "fetch", "--no-tags", "--depth=1",
                                                     pinned.URL, *revisions], self.work)
                self.command("materialize", PY + ["setup.py", "--upstream-git", upstream], root)
                require_pins(root)
                if (root / ".lake/build").exists():
                    raise ValueError("Project output directory already exists")
                if args.packages:
                    shutil.copytree(args.packages, root / ".lake/packages")
            self.record["initial_project_oleans"] = len(list((root / ".lake/build/lib/lean").glob("*.olean")))

        if args.tier == "cold" or args.fetch_toolchain:
            with self.stage("fetch-toolchain"):
                self.install_toolchain()
        with self.stage("locked-dependencies"):
            if os.name == "nt":
                git = shutil.which("git", path=self.env["PATH"])
                gnu_tar = Path(git).resolve().parents[1] / "usr/bin/tar.exe" if git else None
                if gnu_tar and gnu_tar.is_file():
                    # Lake on localized Windows may select system tar despite PATH.
                    # Keep GNU tar and its support DLLs available to this private run.
                    shutil.copy2(gnu_tar, root / "tar.exe")
                    self.env["PATH"] = str(gnu_tar.parent) + os.pathsep + self.env["PATH"]
                    self.env.update(TAR_OPTIONS="--force-local --no-unquote", LANG="C.UTF-8", LC_ALL="C.UTF-8")
                    self.record["lake_tar"] = "Git for Windows GNU tar"
            self.command("lean-version", ["lean", "--version"], root)
            version = (self.work / "lean-version.log").read_text("utf-8").strip()
            self.record["lean"] = version
            self.command("lake-version", ["lake", "--version"], root)
            self.record["lake"] = (self.work / "lake-version.log").read_text("utf-8").strip()
            # Cold Git operations in this helper must see the same isolated environment.
            pkg_cmd = PY + [Path(__file__).with_name("fetch_lean_packages.py"), "--formal-manifest",
                            root / "lake-manifest.json"]
            if args.packages or args.project_cache:
                pkg_cmd.append("--already-installed")
            self.command("package-checkouts", pkg_cmd, root)
            self.command("lake-lean-version", ["lake", "env", "lean", "--version"], root)
            rebuild.check_toolchain(version, self.record["lake"], (self.work / "lake-lean-version.log").read_text("utf-8"))
            manifest = json.loads((root / "lake-manifest.json").read_text("utf-8"))
            self.record["packages"] = {p["name"]: p["rev"] for p in manifest["packages"]}

        if args.lean_smoke or args.tier != "quick":
            self.record["project_scheduler"] = {
                "lake_threads": args.jobs, "targets_per_batch": args.jobs, "lean_threads_per_module": 1,
            }
        if args.lean_smoke:
            with self.stage("lean-certificate-smoke"):
                modules = ("AlternatingMoments", "CertTree")
                imports = set()
                for m in modules:
                    imports.update(re.findall(r"^import (Mathlib[.\w]+)$", (root / (m + ".lean")).read_text("utf-8"), re.M))
                self.command("smoke-dependencies", ["lake", "exe", "cache", "get", *sorted(imports)], root)
                with rebuild.module_scheduler(root, args.jobs, self.env) as (lake, env):
                    for offset in range(0, len(modules), args.jobs):
                        batch = modules[offset:offset + args.jobs]
                        self.command(f"smoke-build-{offset}", [*lake, *("+" + m for m in batch)], root, env)
                names = [s for s in audit.declarations((root / "Axioms.lean").read_text("utf-8"))
                         if s.startswith("AlternatingMoments.") or s in ("GaussianChains.Cert.accept_sound",
                                                                         "GaussianChains.Cert.bracket_sound")]
                snippet = self.work / "Smoke.lean"
                snippet.write_text("import AlternatingMoments\nimport CertTree\n" +
                                   "".join(f"#print axioms {s}\n" for s in names), "utf-8")
                self.command("smoke-axioms", ["lake", "env", "lean", snippet], root)
                actual = audit.transcript((self.work / "smoke-axioms.log").read_text("utf-8"), names)
                if len(actual) != 6:
                    raise ValueError("Unexpected smoke query inventory")
                self.record["smoke_axioms"] = actual
                self.record["project_modules_confirmed_built_from_source"] = len(modules)
            return

        if args.project_cache:
            with self.stage("validate-prebuilt-traces"):
                self.command("check-cached-graph", ["lake", "--no-cache", "--no-build", "--rehash", "build"], root)
        else:
            with self.stage("compile-all-project-modules"):
                cmd = PY + ["rebuild.py", "--upstream-git", upstream, "--batch-size", str(args.jobs)]
                if args.packages:
                    cmd.append("--installed-dependencies")
                self.command("build", cmd, root)
                self.record["project_modules_confirmed_built_from_source"] = len(tomllib.loads(
                    (root / "lakefile.toml").read_text("utf-8"))["lean_lib"][0]["roots"])

        with self.stage("axiom-audit"):
            config = tomllib.loads((root / "lakefile.toml").read_text("utf-8"))
            roots = config["lean_lib"][0]["roots"]
            if {p.stem for p in (root / ".lake/build/lib/lean").glob("*.olean")} != set(roots):
                raise ValueError("Unexpected project object inventory")
            self.command("central-axioms", ["lake", "env", "lean", root / "Axioms.lean"], root)
            self.record["central_axioms"] = audit.central(root, (self.work / "central-axioms.log").read_text("utf-8"))
            self.record["central_lean_audit_executed"] = True
            sites = audit.sites(root)
            if len(sites) != 264:
                raise ValueError("Module-local axiom site inventory changed")
            (self.work / "axiom-sites.json").write_text(json.dumps(sites, indent=2) + "\n", "utf-8")
            self.record.update(project_modules=len(roots), source_query_sites=len(sites),
                               module_queries_from="reused build traces" if args.project_cache else "new compilations")
        if args.tier == "quick":
            return

        study_work = self.work / "assembled-study"
        if args.tier == "cold":
            with self.stage("recompute-paper-numerics"):
                self.command("numerics", PY + [root.parent / "study/reproduce.py", "numeric", "--work-dir",
                                               study_work, "--upstream-git", upstream], root)
                self.record["paper_numerics_completed"] = True
        with self.stage("regenerate-certificate-inputs"):
            cmd = PY + [root / "replay_certificates.py", "--work-dir", study_work, "--upstream-git", upstream]
            if args.tier == "cold":
                cmd.append("--use-numeric-transcript")
            self.command("certificates", cmd, root)
            self.record["certificate_regeneration_completed"] = True
        with self.stage("cross-check-lean-python-grid-tables"):
            self.env["PYTHONPATH"] = str(study_work / "code")
            self.command("grid-tables", PY + [root / "replay_grid_tables.py"], root)

    def install_toolchain(self):
        if platform.machine().lower() not in {"amd64", "x86_64"} or platform.system() not in TOOLCHAINS:
            raise ValueError("Cold bootstrap supports Windows/Linux x86-64")
        name, checksum = TOOLCHAINS[platform.system()]
        filename = "lean-4.28.0-" + name
        url = "https://github.com/leanprover/lean4/releases/download/v4.28.0/" + filename
        for key in ("MATHLIB_CACHE_DIR", "ELAN_HOME", "XDG_CACHE_HOME", "XDG_CONFIG_HOME"):
            self.env[key] = str(self.work / key.lower())
        archive = self.work / filename
        self.command("download-toolchain", ["curl", "--fail", "--location", "--retry", "3", "--output", archive, url],
                     self.work)
        if sha(archive) != checksum:
            raise ValueError("Lean binary distribution checksum mismatch")
        tar = Path(os.environ["SystemRoot"]) / "System32/tar.exe" if os.name == "nt" else "tar"
        self.command("unpack-toolchain", [tar, "-xf", archive], self.work)
        toolbin = self.work / ("lean-4.28.0-" + platform.system().lower()) / "bin"
        if not (toolbin / ("lean.exe" if os.name == "nt" else "lean")).is_file():
            raise ValueError("Missing private toolchain executable")
        self.env["PATH"] = str(toolbin) + os.pathsep + self.env["PATH"]
        self.record["toolchain_archive_sha256"] = checksum


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tier", choices=["quick", "full", "cold"])
    p.add_argument("--work-dir", required=True, type=Path, help="new directory outside the source and caches")
    p.add_argument("--jobs", default=2, type=int, help="parallel Lake workers / maximum project targets per batch")
    p.add_argument("--project-cache", type=Path, help="trusted, matching, fully built formalization directory (quick)")
    p.add_argument("--lean-smoke", action="store_true", help="compile two foundational Lean modules (quick)")
    p.add_argument("--fetch-toolchain", action="store_true",
                   help="fetch a private hash-pinned Lean binary for a Lean mode (automatic for cold)")
    p.add_argument("--packages", type=Path, help="copy an installed third-party .lake/packages directory (full)")
    p.add_argument("--upstream-git", type=Path, help="read pinned inputs from a local upstream (full or --lean-smoke)")
    args = p.parse_args()
    for key in ("work_dir", "project_cache", "packages", "upstream_git"):
        if path := getattr(args, key):
            setattr(args, key, path.resolve())
    if args.jobs < 1:
        p.error("--jobs must be positive")
    if (args.project_cache or args.lean_smoke) and args.tier != "quick" or args.project_cache and args.lean_smoke:
        p.error("Choose one quick Lean mode")
    if args.packages and args.tier != "full" or args.upstream_git and not (args.tier == "full" or args.lean_smoke):
        p.error("Local dependencies are available only for full verification or quick Lean smoke as documented")
    if args.fetch_toolchain and args.tier == "quick" and not (args.lean_smoke or args.project_cache):
        p.error("Choose a quick Lean mode with --fetch-toolchain")
    if any(args.work_dir.is_relative_to(path) for path in (ROOT, args.project_cache, args.packages, args.upstream_git) if path):
        p.error("Choose an output directory outside the sources and caches")
    try:
        args.work_dir.mkdir(parents=True)
    except OSError as error:
        p.error(str(error))
    check = Verification(args)
    start = time.monotonic()
    code = 0
    try:
        check.execute()
        check.record["status"] = "passed"
    except (Exception, SystemExit, KeyboardInterrupt) as error:
        check.record["status"] = "failed"
        check.record["error"] = str(error) or type(error).__name__
        print(check.record["error"], file=sys.stderr)
        code = 130 if isinstance(error, KeyboardInterrupt) else 1
    finally:
        check.record.update(exit_code=code, elapsed_s=round(time.monotonic() - start, 3),
                            disk_free_final_bytes=shutil.disk_usage(args.work_dir).free)
        check.save()
    return code


if __name__ == "__main__":
    sys.exit(main())
