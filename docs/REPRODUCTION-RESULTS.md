# Independent-environment reproduction record

The Linux cold command at `46c6098f56a797f8a71bd933eb820f65b5c3429f` passed all ten stages with exit 0 in **5 h 27 min 24.717 s**. The release team operated the fresh container on the project lead's machine. Independent human review and a reproduction by a separate research group remain open.

| Check | Environment and inputs | Evidence |
|---|---|---|
| Cold proof and numerical pipeline | Debian 12, new container and new verification directory. The toolchain, nine Git checkouts and the mathlib dependency cache are retrieved over the network. The workspace started with zero project objects. All 1,141 modules compiled, 62 central queries ran, and the numerical, regeneration and grid checks passed. | [Cold driver report](../reports/cold-linux.json) · [Measurements and transcript fingerprints](../reports/cold-linux-measurements.json) |
| Linux CI command, initial scheduler | Separate clean Debian container at `5e3a38c`, one CPU and 2 GiB RAM. Two Lean modules compiled from zero project objects, six axiom queries reran, 1,926 dependency cache files were fetched. | [Driver report](../reports/linux-ci-command.json), exit 0 in 219.536 s. GitHub-hosted execution is tracked separately. |
| Linux CI command, revised scheduler | Separate clean Debian container at `46c6098`, 1.5 CPUs and 3 GiB RAM. Two project modules built from zero objects and six live axiom queries passed. | [Driver report](../reports/linux-ci-command-scheduled.json), exit 0 in 167.922 s. [Observed compiler overlap](../reports/linux-ci-scheduler-observation.json) |
| Historical numerical programs | Separate Linux process and isolated study directory. The certificate transcript is compared to its reference. | [Numerical report](../reports/numerical-linux.json) |
| Windows full, revised scheduler | The project lead selected Linux cold for complete source verification. The final Windows full command was skipped before launch. | [Recorded scope](../reports/windows-full-status.json). Earlier Windows cached-graph, compilation-sample and interrupted-run evidence remain available below. |
| Windows quick with historical objects | The candidate validated the cached graph (4,085 Lake targets; 1,141 project objects), reran the 62 central queries and read 264 query sites from build traces. Zero project modules were recompiled. | [Driver report](../reports/quick-warm-windows.json), exit 0 in 582.250 s. |
| Central axiom declarations | Fresh Lean query against existing project objects, reported separately from project compilation. | [Central transcript](../reports/axioms-public.txt) |
| Parallel compilation experiment | Fresh outputs for four Windows modules at each worker count. | [Performance report](PERFORMANCE.md) |

## What the cold run checked

| Stage | Observation | Elapsed seconds |
|---|---|---:|
| Source compilation and rebuild-driver audit | 1,141 of 1,141 project roots generated objects and traces. The default Lake graph completed 4,085 build jobs including dependencies. | 19,347.037 |
| Separate axiom audit | All 62 central outputs matched the frozen transcript. All 264 source query sites (223 distinct declarations) matched the separately rerun Windows queries by module, line, declaration and axiom set. | 69.935 |
| Paper numerics | The frozen driver matched 243 certificate, 21 supplementary and two lines from each of the two rounding transcripts, using its strict-field comparator. | 87.166 |
| Certificate regeneration | The committed candidate inputs matched regenerated strip and width-22 data; the replay checked all twelve original width-22 trees. | 18.376 |
| Five Lean/Python grid comparisons | At each of widths 8, 8.25 and 8.75, 49,158 integer endpoints agreed. The width-22 face comparison matched 48,000 midpoints and three maximum radii. The width-22 atlas comparison matched 192,000 integer endpoints. | 28.546 |

The stage timings exclude the initial toolchain and package preparation unless those operations run inside the stage. The source compilation stage includes the first official mathlib cache retrieval and its own audit query. The end-to-end time includes every stage. [Machine report](../reports/cold-linux.json) · [Grid output and log hashes](../reports/cold-linux-measurements.json) · [Independent cached-object audit](../reports/axioms-all-sites.json)

## Linux environment

The x86-64 host ran Docker Engine 29.0.1 via the WSL2 kernel `6.6.87.2-microsoft-standard-WSL2`. The processor was an Intel Core i7-14650HX and physical RAM was 32 GiB. The Docker VM had 24 visible logical CPUs and about 15.47 GiB RAM. The verification container had a four-CPU quota, a 7 GiB RAM limit and a 10 GiB total memory-plus-swap limit. Its overlay filesystem had about 932 GiB free before starting the candidate. Space is shared with the host virtual disk.

The starting image was `public.ecr.aws/docker/library/python@sha256:fd95fa221297a88e1cf49c55ec1828edd7c5a428187e67b5d1805692d11588db` (CPython 3.12.10, Debian bookworm). System tools installed from the Debian feed included Git 2.39.5, curl, zstd and tar. The proof commit was `05f75bce036b3b399c4b6df8eadaabfbe52ff6b5`. A local Git bundle supplied the candidate commit `46c6098f56a797f8a71bd933eb820f65b5c3429f` on top of the public Git checkout. The detached checkout was clean. The [driver and environment inventory](../reports/cold-driver-inputs.json) binds the seven changed verification inputs to exact hashes. No host package directory, proof objects, Python environment or credentials were mounted. The driver validates the proof inventory against the v1.1.0 digest.

```sh
python -B scripts/verify.py cold --work-dir /verify-cold --jobs 3
```

The Lean 4.28.0 Linux archive has SHA-256 `ceb3a3f844f7aebf63245e2b51c28d5b0ed38942c19f93cf3febd520302160bd`. Mathlib and its dependencies use immutable Git revisions and the official prebuilt mathlib cache. The candidate compiles project modules from source. The [reproduction guide](REPRODUCTION.md) describes the cache boundary, numerical checks, commands for Windows/Linux and report fields.

Earlier Linux provisioning and pre-freeze driver runs were stopped after 20 and 90 project objects respectively. The initial candidate commit `5e3a38c` then produced 394 Linux objects and 149 Windows objects before both checks were stopped at completed Lake batch boundaries to switch schedulers. Both drivers recorded exit 1. Their object-and-trace inventories are retained as partial evidence. The revised candidate starts again from zero. [Interrupted checkpoints](../reports/pre-scheduler-checkpoints.json)
