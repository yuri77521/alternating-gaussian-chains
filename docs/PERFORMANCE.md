# Compilation performance

## End-to-end Linux cold run

The verified command at `46c6098f56a797f8a71bd933eb820f65b5c3429f` completed in **19,644.717 s** (5 h 27 min 24.717 s), including toolchain retrieval, source compilation, repeated axiom checks, numerical reproduction and certificate regeneration. The build stage occupied **19,347.037 s**. It includes acquisition of the official dependency cache and the rebuild driver's central audit. The separately timed outer axiom stage took 69.935 s.

The sampler recorded a maximum process-tree RSS of **13,502,709,760 bytes (12.58 GiB)** in 97,815 observations at a requested 0.2-second interval. Shared mapped pages contribute to each process's RSS. The kernel recorded a **7,516,200,960-byte cgroup peak** (about 7 GiB), including charged file cache, with zero OOM kills. This container had a four-CPU quota, 7 GiB RAM and 3 GiB additional swap. The proof workspace occupied 9,132,559,016 bytes at completion, including 2,617,425,247 bytes of project build outputs and 2,806,438,946 bytes in the third-party packages directory.

All 1,141 project compiler traces contain the single-thread argument `-j1`. The job limit was three. Three distinct `BandVerifiedCacheProof*Part0` root compilers were observed concurrently. The broader sampler also saw dependency tool compilation during cache setup. For other worker counts, the paired experiments below provide matched workloads. The final Windows full run was skipped at the project lead's request. [Driver report](../reports/cold-linux.json) · [Measurement details](../reports/cold-linux-measurements.json) · [Environment](REPRODUCTION-RESULTS.md)

## Verification scheduler

The release scheduler sets the number of Lake workers from `--jobs` and passes `-j1` to each project compiler. On Windows, two independent sources (`BandVerifiedCachePacking` and `BandVerifiedCacheRangeDefs`) were compiled at both settings. Each run began with an empty project object directory. The original Lake configuration then rehashed and accepted the new objects with building disabled.

| Test setup | Jobs | Elapsed seconds | Peak sampled process-tree RSS, bytes | Simultaneous project compilers observed |
|---|---:|---:|---:|---:|
| Full pinned Lake configuration and third-party packages | 1 | 6.188 | 745,652,224 | 1 |
| Full pinned Lake configuration and third-party packages | 2 | 3.359 | 1,010,659,328 | 2 |
| Two core-only sources in a minimal Lake package | 1 | 1.766 | 355,921,920 | 1 |
| Two core-only sources in a minimal Lake package | 2 | 1.125 | 586,350,592 | 2 |

All four runs exited 0. The two sources use Lean core and exercise compiler scheduling without the large arithmetic workloads of later certificate pages. Wall time and memory within each setup can be compared across its two worker counts. These are single observations on a shared machine. In the full configuration, the two compilers overlapped from 1.468 s to 3.250 s after launch. psutil 7.1.3 sampled at a requested 20 ms interval. [Full configuration measurements](../reports/scheduler-proof-config-windows.json) · [Minimal package measurements](../reports/benchmark-lake-scheduler-windows.json)

A separate clean Linux run of the CI command at commit `46c6098f56a797f8a71bd933eb820f65b5c3429f` observed the two production compiler processes `CertTree` and `AlternatingMoments` overlapping for at least 9.472 seconds. Each used `-j1`. The whole quick Lean check, including provisioning, exited 0 in 167.922 seconds. [Linux process observations](../reports/linux-ci-scheduler-observation.json) · [CI command report](../reports/linux-ci-command-scheduled.json)

To repeat the minimal-package experiment from the repository root, use CPython 3.12.10, psutil 7.1.3, the pinned Lean and Lake on PATH, and a new output directory. The script invokes the verification scheduler and checks the resulting trace arguments.

```sh
python -B scripts/benchmark_compile.py --lake-sample --jobs 1 2 --interval 0.02 --out ../scheduler-sample
```

## Four-module direct compilation

Four independent Lean modules were compiled from source on the same Windows machine. Each worker launched its own compiler with one Lean thread. Both runs produced all four nonempty objects. The two-worker run followed the one-worker run. The operating-system file cache and competing processes varied, so this pair does not determine a scaling factor.

| Concurrent compilations | Elapsed seconds | Peak sampled process-tree RSS (GiB) | Observed simultaneous Lean compilers | Exit |
|---:|---:|---:|---:|---:|
| 1 | 179.078 | 2.160 | 1 | 0 |
| 2 | 59.250 | 3.587 | 2 | 0 |

The timed workload comprised `ArcQuadrants`, `CertTree`, `ChainGeometry` and `StripSupports`. Each module imports third-party dependencies directly. Each compiler elaborated the source into a new output directory. Dependency retrieval and checkout preparation took place before timing. These four modules do not include the large generated strip or width-22 certificate shards. Use the [reproduction results](REPRODUCTION-RESULTS.md) for whole-project status and the [JSON observations](../reports/benchmark-windows.json) for bytes, sample counts, timestamps and input details.

## Hardware and measurement

Windows 11 x86-64 build 26200 ran on an Intel Core i7-14650HX with 16 physical cores, 24 logical processors and 32 GiB installed memory. The workspace volume had 1.22 TiB free before preparation. CPython 3.12.10, psutil 7.1.3, Lean 4.28.0, Lake 5.0.0-src+7e01a1b and mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` were used. Nine local dependency checkouts and their compiled objects were copied. The project object directory began empty.

Elapsed time includes launching Lake and Lean and writing the four compiler objects. The sampler requested observations every 0.2 seconds and used a monotonic clock. At each observation it summed the resident set sizes of the worker and its living descendants. Shared pages may be counted more than once and short peaks may fall between observations. Timing includes scheduler contention, filesystem caching, and the polling delay at exit. Each configuration was measured once. The machine also performed other release checks during the sample.

## Repeat the measurement on Windows or Linux

Use the prepared proof directory from a full or cold verification. Use a separate Python 3.12.10 virtual environment for the optional sampler. In a shell where the pinned `lake` and `lean` are on `PATH`, run from the repository root. Replace the verification directory with the one used for your run. The benchmark requires a new output directory each time.

```sh
python -m pip install psutil==7.1.3
python -B scripts/benchmark_compile.py --formalization ../full-work/source/formalization --out ../bench-1-2 --jobs 1 2
```

The command and forward-slash paths work in PowerShell 7 and Linux shells. Each worker runs `lake env lean -j1 -o <new-object> <module>.lean` with `LEAN_NUM_THREADS=1`. Raw compiler output stays in each configuration directory. `benchmark.json` contains the measurements and the command exits nonzero on compilation failure. To investigate cache warming, repeat with a new output path and `--jobs 2 1`, record the order, and retain both reports.

## Whole-project attempts

The project lead selected the revised Linux cold run for complete source verification and skipped the corresponding Windows full run before launch. The Windows timings below cover their stated samples or interrupted work. [Windows run status](../reports/windows-full-status.json)

A Windows two-worker source build was stopped after 262.968 seconds when available host memory dropped below 0.5 GiB during concurrent release runs. It produced two of the required 1,141 objects. The sampler saw one Lean child at peak and a maximum process-tree RSS of 2,160,803,840 bytes. Exit 15 records the deliberate termination. This observation bounds the initial segment only. [Interrupted run](../reports/windows-build-attempt.json)

### Lake scheduling in the measured candidate

Two production-entry runs at `5e3a38c` were stopped at batch boundaries after diagnosing the scheduler. The Linux cold CLI ran 3,526.485 s, produced 394 objects with traces, and reached a 5,613,240,320-byte sampled peak for the compile stage. Windows full ran 2,734.812 s, produced 149 objects with traces, and reached a 3,408,019,456-byte sampled peak for the whole CLI. Both ended with code 1. [Incomplete-run measurements](../reports/pre-scheduler-checkpoints.json)

The full and cold commands at commit `5e3a38cf0ce8505d74bb7d3eb88fb3f602e9db05` accept a batch size. On the tested Linux host, an observed two-target Lake invocation compiled two independent proof pages sequentially. Relative to the start of Lake, the first compiler began at 2.040 s and wrote its object at 11.730 s. The second began at 11.880 s and wrote its object at 20.438 s. Neither page imports the other, including through intermediate project modules. Linux process start ticks and object timestamps place the two compilations in sequence. The measured whole-project setting is therefore reported as a two-target batch. The separate four-module benchmark above explicitly launches up to two processes. [Process and object observations](../reports/early-scheduler-linux.json)
