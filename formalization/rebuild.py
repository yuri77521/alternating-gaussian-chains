"""Build all project modules and audit their exported certificates.

The default starts with empty project outputs. --resume continues an earlier
local build using Lake's dependency traces and reruns the final audit.
"""
import argparse
from contextlib import contextmanager
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
from audit import central

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "7e01a1bf5c70fc6167d49c345d3bf80596e9a79b"
LAKE_VERSION = "Lake version 5.0.0-src+7e01a1b (Lean version 4.28.0)"


def check_toolchain(lean, lake, lake_lean):
    if not re.search(r"\bversion 4\.28\.0\b", lean) or LEAN_COMMIT not in lean:
        raise ValueError(f"Use Lean 4.28.0 commit {LEAN_COMMIT}.")
    if lake.strip() != LAKE_VERSION or lean.strip() != lake_lean.strip():
        raise ValueError("Lake or its selected Lean differs from the pinned toolchain")


@contextmanager
def module_scheduler(root, jobs, env):
    """Let one Lake schedule ready targets, with one thread per project compiler."""
    # Lake and its compiler children otherwise inherit the same thread limit.
    # The pinned Lake excludes weakLeanArgs from artifact dependency hashes.
    with tempfile.NamedTemporaryFile(dir=root, prefix=".project-jobs-", suffix=".toml",
                                     delete=False, mode="w", encoding="utf-8", newline="\n") as f:
        config = Path(f.name)
    try:
        config.write_text('weakLeanArgs = ["-j1"]\n' + (root / "lakefile.toml").read_text("utf-8"),
                          encoding="utf-8", newline="\n")
        yield ["lake", "--file=" + config.name, "--no-cache", "build"], dict(env, LEAN_NUM_THREADS=str(jobs))
    finally:
        config.unlink(missing_ok=True)


def proof_text(code):
    """Strip Lean's nested block comments and prose strings for the source audit."""
    output = []
    pos = depth = 0
    while pos < len(code):
        if code.startswith("/-", pos):
            depth += 1
            output.append(" ")
            pos += 2
        elif depth and code.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif code.startswith("--", pos):
            end = code.find("\n", pos)
            pos = len(code) if end < 0 else end
        elif code[pos] == '"':
            pos += 1
            while pos < len(code) and code[pos] != '"':
                pos += 2 if code[pos] == "\\" else 1
            pos += 1
            output.append(" ")
        else:
            output.append(code[pos])
            pos += 1
    return "".join(output)


def run(args, capture=False):
    if capture:
        return subprocess.check_output(args, cwd=ROOT, encoding="utf-8")
    subprocess.run(args, cwd=ROOT, check=True)


def check_sources(modules):
    paths = [ROOT / (module + ".lean") for module in modules]
    files = set(ROOT.glob("*.lean"))
    if set(paths) != files:
        raise SystemExit("The Lake roots and the proof source inventory differ.")
    forbidden = re.compile(
        r"\b(?:sorry|admit|sorryAx|native_decide|axioms?|constant|constants|"
        r"unsafe|partial|run_tac|run_cmd|ofReduceBool|ofReduceNat|implemented_by|extern)\b"
    )
    imports = set()
    for path in paths:
        code = path.read_text(encoding="utf-8")
        if forbidden.search(code) and (match := forbidden.search(proof_text(code).replace("#print axioms ", ""))):
            raise SystemExit(f"Inspect forbidden proof token {match[0]} in {path.name}.")
        imports.update(re.findall(r"^import (Mathlib(?:\.[\w.]+)*)$", code, re.M))
    return sorted(imports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-git", type=Path)
    parser.add_argument("--installed-dependencies", action="store_true")
    parser.add_argument("--resume", action="store_true",
                        help="continue the existing local build and retain completed certificate pages")
    parser.add_argument("--batch-size", type=int, default=2,
                        help="prebuild this many modules at a time (default 2); zero goes directly to the default build")
    args = parser.parse_args()
    cmd = [sys.executable, "setup.py"]
    if args.upstream_git:
        cmd.extend(["--upstream-git", str(args.upstream_git.resolve())])
    run(cmd)
    build = ROOT / ".lake/build"
    if not args.resume and build.exists() and any(build.rglob("*.olean")):
        raise SystemExit("Use a fresh checkout for a cold rebuild, or --resume to continue this checkout.")
    check_toolchain(run(["lean", "--version"], True), run(["lake", "--version"], True),
                    run(["lake", "env", "lean", "--version"], True))
    config = tomllib.loads((ROOT / "lakefile.toml").read_text("utf-8"))
    roots = config["lean_lib"][0]["roots"]
    imports = check_sources(roots)
    if not args.installed_dependencies:
        run(["lake", "exe", "cache", "get", *imports])
    manifest = json.loads((ROOT / "lake-manifest.json").read_text("utf-8"))
    for dep in manifest["packages"]:
        d = ROOT / manifest["packagesDir"] / dep["name"]
        rev = run(["git", "-C", str(d), "rev-parse", "HEAD"], True).strip()
        if rev != dep["rev"]:
            raise SystemExit(f"Dependency revision mismatch for {dep['name']}.")
        if run(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=no"], True).strip():
            raise SystemExit(f"Tracked source differs from the pinned {dep['name']} checkout.")
    if args.batch_size < 0:
        parser.error("batch size must be nonnegative")
    if args.batch_size:
        root_set = set(roots)
        deps = {m: root_set.intersection(re.findall(r"^import ([\w.]+)", (ROOT/(m+".lean")).read_text("utf8"), re.M))
                for m in roots}
        order = list(graphlib.TopologicalSorter(deps).static_order())
        if args.resume:
            lib = build / "lib/lean"
            order = [m for m in order if not ((lib/f"{m}.olean").is_file()
                                              and (lib/f"{m}.trace").is_file())]
        with module_scheduler(ROOT, args.batch_size, os.environ) as (lake, env):
            for offset in range(0, len(order), args.batch_size):
                group = order[offset:offset+args.batch_size]
                subprocess.run([*lake, *("+" + m for m in group)], cwd=ROOT, check=True, env=env)
    # Lake validates the complete graph again, including its previous outputs.
    run(["lake", "--no-cache", "build"])
    for name in roots:
        if not (build / "lib/lean" / f"{name}.olean").is_file():
            raise SystemExit(f"The default target did not compile {name}.")
    audit = ROOT / "Axioms.lean"
    result = run(["lake", "env", "lean", str(audit)], True)
    print(result, end="")
    actual = central(ROOT, result)
    print(f"Verified {len(roots)} project modules and {len(actual)} audited declarations.")


if __name__ == "__main__":
    main()
