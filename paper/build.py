"""Build the citation edition of the two manuscripts from a repository checkout."""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
STUDY = HERE.parent / "study"
FROZEN = STUDY / "manuscript" / "paper"
SHARED = ("clusters.tex", "face.tex", "strip.tex", "point.tex")
EPOCH = "1795996800"  # 30 November 2026 UTC
BUNDLE_ID = "6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c"


def numbering(aux):
    text = aux.read_text(encoding="utf-8")
    labels = dict(re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}", text, re.M))
    citations = dict(re.findall(r"^\\bibcite\{([^}]+)\}\{([^}]+)\}", text, re.M))
    expected = ("th:lock", "th:energy", "th:face", "th:pitch", "th:strip", "th:point")
    if any(labels.get(label) != str(n) for n, label in enumerate(expected, 1)):
        raise ValueError(f"{aux.name}: numbered results differ from the published sequence")
    return labels, citations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", required=True, type=Path)
    parser.add_argument("--font-dir", type=Path, help="local copies of the two pinned Noto OTFs")
    parser.add_argument("--only-cached", action="store_true", help="disable Tectonic bundle downloads")
    parser.add_argument("--keep-logs", action="store_true", help="copy final .log and .aux files as well")
    args = parser.parse_args()
    if sys.implementation.name != "cpython" or sys.version_info[:3] != (3, 12, 10):
        parser.error("use CPython 3.12.10")
    engine = shutil.which("tectonic")
    if not engine or subprocess.check_output([engine, "--version"], text=True).strip() != "Tectonic 0.17.0":
        parser.error("put the upstream Tectonic 0.17.0 executable on PATH")
    frozen = runpy.run_path(str(FROZEN / "build_papers.py"))
    with tempfile.TemporaryDirectory(prefix="gaussian-citation-paper-") as temporary:
        root = Path(temporary)
        source = root / "manuscript" / "paper"
        source.mkdir(parents=True)
        for name in SHARED:
            shutil.copyfile(FROZEN / name, source / name)
        for tex in HERE.glob("*.tex"):
            shutil.copyfile(tex, source / tex.name)
        for figure in frozen["FIGURES"]:
            (root / figure.parent).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(STUDY / figure, root / figure)
        frozen["stage_fonts"](source / "fonts", args.font_dir)
        env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
        command = [engine, "--bundle", frozen["BUNDLE"], "--keep-logs", "--keep-intermediates"]
        if args.only_cached:
            command.append("--only-cached")
        records = []
        for language in ("en", "zh"):
            stem = f"paper-{language}"
            subprocess.run([*command, stem + ".tex"], cwd=source, env=env, check=True)
            log = (source / (stem + ".log")).read_text("utf-8", errors="replace")
            for message in ("Missing character:", "undefined references", "undefined citations", "multiply defined"):
                if message in log:
                    raise ValueError(f"{stem}: {message}")
            records.append(numbering(source / (stem + ".aux")))
        if records[0] != records[1]:
            raise ValueError("the editions differ in a reference or citation number")
        cache = Path(subprocess.check_output([engine, "-X", "show", "user-cache-dir"], text=True).strip())
        # Tectonic 0.17 records the resolved bundle id under its escaped URL.
        key = frozen["BUNDLE"].replace(":", ",58,").replace("/", ",47,")
        if (cache / "hashes" / key).read_text("ascii").strip() != BUNDLE_ID:
            raise ValueError("Tectonic v33 bundle content identifier differs from the reference")
        args.output_dir.mkdir(parents=True, exist_ok=True)
        for language in ("en", "zh"):
            for extension in (("pdf", "log", "aux") if args.keep_logs else ("pdf",)):
                name = f"paper-{language}.{extension}"
                shutil.copyfile(source / name, args.output_dir / name)
        print(f"Both editions agree on {len(records[0][0])} labels and {len(records[0][1])} citations.")


if __name__ == "__main__":
    main()
