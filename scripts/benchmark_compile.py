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
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "formalization"))
from rebuild import module_scheduler

MODULES = ("ArcQuadrants", "CertTree", "ChainGeometry", "StripSupports")
SCHEDULER_MODULES = ("BandVerifiedCachePacking", "BandVerifiedCacheRangeDefs")


def scheduler_sample(directory, output, jobs):
    # Both original project modules use only Lean's core. No external build is needed.
    for name in SCHEDULER_MODULES:
        shutil.copyfile(directory / f"{name}.lean", output / f"{name}.lean")
    (output / "lean-toolchain").write_text("leanprover/lean4:v4.28.0\n", encoding="utf-8")
    roots = json.dumps(SCHEDULER_MODULES)
    config = ('name = "scheduler_sample"\ndefaultTargets = ["Sample"]\n'
              '[[lean_lib]]\nname = "Sample"\n' + f'roots = {roots}\n')
    (output / "lakefile.toml").write_text(config, encoding="utf-8")
    with module_scheduler(output, jobs, os.environ) as (lake, env):
        for i in range(0, len(SCHEDULER_MODULES), jobs):
            batch = SCHEDULER_MODULES[i:i + jobs]
            subprocess.run([*lake, *("+" + name for name in batch)], cwd=output, env=env, check=True)
    # Original configuration must accept the produced objects, without a rebuild.
    subprocess.run(["lake", "--no-build", "--no-cache", "--rehash", "build"], cwd=output, check=True)
    lib = output / ".lake/build/lib/lean"
    for name in SCHEDULER_MODULES:
        trace = json.loads((lib / f"{name}.trace").read_text("utf-8"))
        if not (lib / f"{name}.olean").stat().st_size or not any(
                " -j1 " in row["message"] for row in trace["log"] if row["level"] == "trace"):
            raise RuntimeError(f"Missing expected single-thread compilation of {name}")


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


def measure(directory, output, jobs, interval, lake_sample):
    destination = output / f"j{jobs}"
    destination.mkdir()
    start = time.monotonic()
    command = [sys.executable, "-B", str(Path(__file__).resolve()),
               "--formalization", str(directory), "--out", str(destination),
               "--worker", str(jobs)]
    if lake_sample:
        command.append("--lake-sample")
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
    parser.add_argument("--lake-sample", action="store_true",
                        help="measure the verifier's actual Lake scheduler on two independent project modules")
    parser.add_argument("--worker", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    directory = args.formalization.resolve()
    output = args.out.resolve()
    if args.worker:
        if args.lake_sample:
            scheduler_sample(directory, output, args.worker)
        else:
            worker(directory, output, args.worker)
        return 0
    if min(args.jobs) < 1 or len(set(args.jobs)) != len(args.jobs) or args.interval <= 0:
        parser.error("workers must be distinct positive integers and the interval must be positive")
    output.mkdir(parents=True, exist_ok=False)
    measurements = []
    report = dict(
        method="verification Lake scheduler" if args.lake_sample else "independent direct compilers",
        project_modules=SCHEDULER_MODULES if args.lake_sample else MODULES,
        python=platform.python_version(), psutil=psutil.__version__,
        os=platform.platform(), machine=platform.machine(), cpu_logical=psutil.cpu_count(),
        ram_bytes=psutil.virtual_memory().total, disk_free_bytes=shutil.disk_usage(output).free,
        measurements=measurements,
    )
    for j in args.jobs:
        measurements.append(measure(directory, output, j, args.interval, args.lake_sample))
        (output / "benchmark.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if measurements[-1]["exit_code"]:
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
