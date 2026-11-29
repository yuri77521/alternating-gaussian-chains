"""Measure fresh Lean compilation of a fixed four-module, dependency-independent sample."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

import psutil

MODULES = ("ArcQuadrants", "CertTree", "ChainGeometry", "StripSupports")


def worker(directory, output, jobs):
    def compile_one(module):
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-o", str(output / f"{module}.olean"), f"{module}.lean"],
            check=True, cwd=directory,
        )

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(compile_one, MODULES))
    for module in MODULES:
        if not (output / f"{module}.olean").stat().st_size:
            raise RuntimeError(f"Empty object for {module}")


def sample_tree(root):
    rss = 0
    lean = 0
    try:
        for process in [root, *root.children(recursive=True)]:
            try:
                rss += process.memory_info().rss
                lean += process.name().lower() in {"lean", "lean.exe"}
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                pass
    except psutil.NoSuchProcess:
        pass
    return rss, lean


def measure(directory, output, jobs, interval):
    destination = output / f"j{jobs}"
    destination.mkdir()
    start = time.monotonic()
    command = [sys.executable, "-B", str(Path(__file__).resolve()),
               "--formalization", str(directory), "--out", str(destination),
               "--worker", str(jobs)]
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    with (destination / "compiler.log").open("w", encoding="utf-8") as log:
        process = subprocess.Popen(command, cwd=directory, env=env, stdout=log, stderr=subprocess.STDOUT)
        root = psutil.Process(process.pid)
        peak = count = lean_peak = 0
        while process.poll() is None:
            rss, children = sample_tree(root)
            peak = max(peak, rss)
            lean_peak = max(lean_peak, children)
            count += 1
            time.sleep(interval)
    return {
        "workers": jobs, "elapsed_seconds": round(time.monotonic() - start, 3),
        "peak_sampled_tree_rss_bytes": peak, "peak_sampled_lean_children": lean_peak,
        "interval_seconds": interval, "samples": count, "exit_code": process.returncode,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formalization", type=Path,
                        default=Path(__file__).resolve().parents[1] / "formalization")
    parser.add_argument("--out", required=True, type=Path, help="new output directory")
    parser.add_argument("--jobs", type=int, nargs="+", default=[1, 2])
    parser.add_argument("--interval", type=float, default=0.2)
    parser.add_argument("--worker", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    directory = args.formalization.resolve()
    output = args.out.resolve()
    if args.worker:
        worker(directory, output, args.worker)
        return 0
    if min(args.jobs) < 1 or len(set(args.jobs)) != len(args.jobs) or args.interval <= 0:
        parser.error("workers must be distinct positive integers and the interval must be positive")
    output.mkdir(parents=True, exist_ok=False)
    measurements = []
    report = dict(
        project_modules=MODULES, python=platform.python_version(), psutil=psutil.__version__,
        os=platform.platform(), machine=platform.machine(), cpu_logical=psutil.cpu_count(),
        ram_bytes=psutil.virtual_memory().total, disk_free_bytes=shutil.disk_usage(output).free,
        measurements=measurements,
    )
    for j in args.jobs:
        measurements.append(measure(directory, output, j, args.interval))
        (output / "benchmark.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if measurements[-1]["exit_code"]:
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
