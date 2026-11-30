"""Create local v1.2.0 release assets from the committed release tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
BASE = "05f75bce036b3b399c4b6df8eadaabfbe52ff6b5"
VERSION = "1.2.0"
PREFIX = f"alternating-gaussian-chains-{VERSION}"
REVIEW_FILES = (
    "README.md", "CHANGELOG.md", "AI-CONTRIBUTIONS.md", "THIRD-PARTY.md",
    "RELEASE-NOTES.md", "CITATION.cff", "CITATION.bib", "docs/REVIEWER-GUIDE.md",
    "docs/THEOREM-INDEX.md", "docs/FORMAL-AUDIT.md", "docs/REPRODUCTION.md",
    "docs/REPRODUCTION-RESULTS.md", "docs/PERFORMANCE.md",
    "docs/CITATION.md", "docs/RIGHTS-AND-ARCHIVING.md", "docs/RELEASE-STATUS.md",
    "docs/LITERATURE-AUDIT.md", "docs/NUMERICAL-REPLAY.md", "docs/TRUST-AUDIT.md",
)


def git(*args, cwd=ROOT):
    return subprocess.check_output(["git", *args], cwd=cwd)


def blob(commit, name):
    return git("cat-file", "blob", f"{commit}:{name}")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


COMMON_ASSETS = {"paper-en.pdf", "paper-zh.pdf", "review-materials.zip", "release.json"}


def verify_assets(directory):
    """Require one SHA-256 for each of the five payloads and verify all bytes."""
    metadata = json.loads((directory / "release.json").read_text("utf-8"))
    version = metadata["version"]
    if version not in {VERSION, "1.2.0-rc.1"}:
        raise ValueError("Unsupported release version.")
    required = COMMON_ASSETS | {f"alternating-gaussian-chains-{version}.bundle"}
    names = set()
    for line in (directory / "SHA256SUMS.txt").read_text("ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9.-]+)", line)
        if not match:
            raise ValueError("Malformed line in SHA256SUMS.txt")
        expected, name = match.groups()
        if name not in required or name in names:
            raise ValueError(f"Unexpected or duplicate asset: {name}")
        if digest(directory / name) != expected:
            raise ValueError(f"SHA-256 mismatch for {name}")
        names.add(name)
    if names != required:
        raise ValueError("Missing checksums for " + ", ".join(sorted(required - names)))


def create_assets(destination):
    destination = destination.resolve()
    if destination.is_relative_to(ROOT) or destination.exists():
        raise ValueError("Choose a new output directory outside the checkout.")
    if git("status", "--porcelain", "--untracked-files=normal"):
        raise ValueError("Commit the reviewed files in a clean checkout before packaging.")
    commit = git("rev-parse", "HEAD").decode("ascii").strip()
    git("merge-base", "--is-ancestor", BASE, commit)
    proof_changes = git("diff", "--name-only", BASE, commit, "--", "study",
                        "formalization/*.lean", "formalization/lakefile.toml",
                        "formalization/certificates")
    if proof_changes:
        raise ValueError("The frozen study, Lean proofs or certificate data differ from v1.1.0.")
    if not re.search(rb'^version:\s*["\']?' + re.escape(VERSION.encode()) +
                     rb'["\']?\s*$', blob(commit, "CITATION.cff"), re.MULTILINE):
        raise ValueError("CITATION.cff does not identify this release.")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        stage = Path(temp) / "assets"
        stage.mkdir()
        bundle = stage / f"{PREFIX}.bundle"
        git("bundle", "create", str(bundle), "HEAD")
        if git("bundle", "list-heads", str(bundle)).decode().splitlines() != [commit + " HEAD"]:
            raise ValueError("Release ref moved during packaging or bundle has extra refs.")
        bare = Path(temp) / "verify.git"
        git("init", "-q", "--bare", str(bare))
        git("bundle", "verify", str(bundle), cwd=bare)
        for language in ("en", "zh"):
            name = f"paper-{language}.pdf"
            (stage / name).write_bytes(blob(commit, f"paper/{name}"))

        # Include notices wherever this review packet accompanies the article PDFs.
        extra = git("ls-tree", "-rz", "--name-only", commit, "--", "notices", "reports")
        names = sorted(set(REVIEW_FILES) | {n.decode() for n in extra.split(b"\0") if n})
        with zipfile.ZipFile(stage / "review-materials.zip", "w") as archive:
            for name in names:
                member = zipfile.ZipInfo(name, (2026, 11, 30, 0, 0, 0))
                member.create_system = 3
                member.external_attr = 0o100644 << 16
                archive.writestr(member, blob(commit, name),
                                 compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
        record = {
            "version": VERSION, "git_commit": commit, "formalization_baseline": BASE,
            "bundle_ref": "HEAD", "review_materials": names, "doi": None,
        }
        (stage / "release.json").write_bytes((json.dumps(record, indent=2) + "\n").encode())
        lines = [f"{digest(p)}  {p.name}\n" for p in sorted(stage.iterdir())]
        (stage / "SHA256SUMS.txt").write_bytes("".join(lines).encode("ascii"))
        verify_assets(stage)
        if destination.exists():
            raise FileExistsError(destination)
        os.rename(stage, destination)
    print(f"Packaged {commit} in {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group(required=True)
    operation.add_argument("--output-dir", type=Path, help="package into a new directory")
    operation.add_argument("--verify-dir", type=Path, help="check a delivered directory against its manifest")
    args = parser.parse_args()
    if args.verify_dir is not None:
        verify_assets(args.verify_dir)
        print("Verified SHA-256 of all five required payloads.")
    else:
        create_assets(args.output_dir)
