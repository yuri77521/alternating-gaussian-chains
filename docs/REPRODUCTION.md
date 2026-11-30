# Reproduction guide · v1.2.0 release candidate

Run from a checkout or extracted source distribution using **CPython 3.12.10**. Choose a new sibling output directory for every invocation. See the [observed results](REPRODUCTION-RESULTS.md), [performance measurements](PERFORMANCE.md) and [theorem index](THEOREM-INDEX.md).

| Entry | Recomputed evidence | Cache and scope |
|---|---|---|
| Quick | SHA-256 identity of the v1.1.0 proof tree and frozen study, seven candidate width samples and ten threshold input rows. Three Python programs replay the strip exclusion on 7.99 ≤ s ≤ 8.01, 0.1 ≤ h < 1/6, the width-22 packed-face comparison, and all twelve width-22 contact-word trees (5,638 nodes). Their output must match the archived transcript. At h = 1/6, feasibility fixes every gap. | Offline Python standard library. The six statements retain their original source identity. This command does not execute Lean or reprove results 1–4, the entire strip of result 5, or local uniqueness in result 6. |
| Quick with Lean smoke | The quick checks plus fresh compilation of the alternating-moment module and closed-box checker, with six live axiom queries on these foundational statements. | Uses matching official third-party artifacts. Project objects start empty. This is the automatic Linux CI path. |
| Quick with project cache | The quick checks, source and configuration identity, package revisions, rehashed Lake graph, fresh central audit of all 62 declarations, and checks of all 264 source-level axiom-query sites in existing build traces. | Supply a trusted, complete same-platform build. The verifier operates on a private copy. No project module is compiled. Imported objects and traces are part of this mode's trust boundary. |
| Full | Fresh source compilation of all 1,141 project roots, 62 live central axiom queries, validation of all 264 queries in new compilation traces, master certificate transcript replay, regeneration and checking of Lean inputs, and a comparison of five finite Lean/Python kernel tables. | Project outputs start empty. The nine fixed dependencies may use official compiled artifacts or a copy of your installed package cache. Python generators propose data; Lean checks their mathematical implications. |
| Cold | Full plus fresh acquisition of all external proof inputs and the Lean distribution, all eleven archived numerical groups (including the exploratory searches), and private dependency caches. | Start in a newly provisioned VM/container or clean machine. No host project, library cache, or compiler is mounted. This mode downloads the official compiler and mathlib's official dependency artifacts; the project proofs are compiled locally. |

## Quick on Windows and Linux

Windows PowerShell 7:

~~~powershell
py -3.12 -B scripts/verify.py quick --work-dir ../verify-quick
Get-Content ../verify-quick/report.json
~~~

Linux:

~~~sh
python3.12 -B scripts/verify.py quick --work-dir ../verify-quick
cat ../verify-quick/report.json
~~~

To include a fresh, small kernel check, use the following command. On Windows, replace `python3.12` with `py -3.12`.

~~~sh
python3.12 -B scripts/verify.py quick --lean-smoke --fetch-toolchain --work-dir ../verify-smoke
~~~

The optional `--fetch-toolchain` installs a private, digest-checked Lean binary under the work directory. Omit it when the exact Lean and Lake versions below are already on PATH. To rerun the central audit using an existing build, supply its **formalization directory** containing the restored Lean sources, manifest, `.lake/build` and all nine package checkouts with their Git metadata.

~~~sh
python3.12 -B scripts/verify.py quick --project-cache ../trusted-copy/formalization --work-dir ../verify-cache
~~~

Copying a cache costs several GB of space and can take minutes. The command `lake --no-cache --no-build --rehash build` must find the graph up to date. Any missing or stale build target fails the check. Use Full to rebuild from source when cache provenance is unclear.

## Full

Windows:

~~~powershell
py -3.12 -B scripts/verify.py full --fetch-toolchain --work-dir ../verify-full --jobs 2
~~~

Linux:

~~~sh
python3.12 -B scripts/verify.py full --fetch-toolchain --work-dir ../verify-full --jobs 2
~~~

Install Git, curl, tar and, on Linux, zstd. The Windows system bsdtar can extract the official ZIP. For offline use with the pinned compiler already on PATH, omit `--fetch-toolchain`, pass `--packages ../previous/formalization/.lake/packages` and `--upstream-git ../alternating-particle-chains`. The package directory must include clean pinned Git checkouts, release tags and built artifacts for the same platform; the upstream repository must contain both revisions in the table below. The verifier copies the package directory and checks the nine revisions and tracked sources.

On Windows, the private toolchain ZIP is extracted with system bsdtar. If Git for Windows supplies `usr/bin/tar.exe`, the driver then makes its GNU tar and supporting DLLs available to Lake in the private build workspace. This accommodates the localized-system-tar failure reported during ProofWidgets extraction. An existing complete package cache avoids that acquisition step. [Historical diagnostic](../VERIFICATION.md#windows-tar-diagnostic)

`--jobs N` gives one Lake scheduler N worker threads and at most N project targets per dependency-ordered batch. Independent, ready modules can compile concurrently. Each project's Lean compiler receives `-j1` through a temporary copy of the pinned Lake configuration with `weakLeanArgs`; the final graph check uses the original configuration. Dependency setup has its own scheduling. Use `--jobs 1` for serial project compilation, particularly on memory-constrained machines. Larger certificate modules can use several GiB per compiler. See the [measured concurrency and memory use](PERFORMANCE.md) and [Lake's argument and trace semantics](https://github.com/leanprover/lean4/blob/7e01a1bf5c70fc6167d49c345d3bf80596e9a79b/src/lake/Lake/Config/LeanConfig.lean#L162-L176).

## Cold

Start with a new x86-64 Windows or Linux environment, not a workspace with global proof caches. Transfer a fresh repository clone or the candidate's Git bundle and check out its exact commit before invoking the entry point. The reference Linux userland is Debian bookworm with the official CPython 3.12.10 image. Install Git, curl, tar, zstd and CA certificates. Record the image digest, available CPU, RAM and disk. The [observed run](REPRODUCTION-RESULTS.md) gives the exact image and machine limits.

For a Linux Docker run, start in the directory containing the [verified candidate assets](RELEASE-STATUS.md#local-release-assets). The example copies just the bundle and release metadata into a new container and pins the system packages to the [tested versions](../reports/cold-driver-inputs.json). If a package has rotated out of the Debian feed, use a Debian snapshot that contains that version.

~~~sh
docker run -d --name chain-rc --cpus 4 --memory 7g --memory-swap 10g \
  public.ecr.aws/docker/library/python@sha256:fd95fa221297a88e1cf49c55ec1828edd7c5a428187e67b5d1805692d11588db sleep infinity
docker cp alternating-gaussian-chains-1.2.0-rc.1.bundle chain-rc:/candidate.bundle
docker cp release.json chain-rc:/release.json
docker exec chain-rc sh -ec 'apt-get update -qq && apt-get install -y --no-install-recommends \
  git=1:2.39.5-0+deb12u3 curl=7.88.1-10+deb12u15 tar=1.34+dfsg-1.2+deb12u1 \
  zstd=1.5.4+dfsg2-5+deb12u1 xz-utils=5.4.1-1+deb12u2 ca-certificates=20250419~deb12u2'
docker exec chain-rc git clone /candidate.bundle /source
docker exec -w /source chain-rc python -c 'import json,subprocess; assert subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip()==json.load(open("/release.json"))["git_commit"]'
docker exec -w /source chain-rc python -B scripts/verify.py cold --jobs 3 --work-dir /verify-cold
docker cp chain-rc:/verify-cold/report.json ./cold-report.json
~~~

~~~powershell
py -3.12 -B scripts/verify.py cold --work-dir ../verify-cold --jobs 2
~~~

~~~sh
python3.12 -B scripts/verify.py cold --work-dir ../verify-cold --jobs 2
~~~

Cold downloads the toolchain and historical inputs, creates private mathlib and toolchain caches, and starts with zero compiled project objects. VM/container isolation is supplied by the researcher; selecting this tier on an ordinary workstation does not establish a clean OS. The cold numerical driver strictly compares the certificate and witness lines in four archived transcripts. It reuses the master transcript just computed in this run when regenerating Lean input files. Floating-point exploration may differ by platform. The final grid comparison evaluates five finite Lean tables against Python integers. Figure and PDF reproduction are documented separately in the [numerical report](NUMERICAL-REPLAY.md) and [paper directory](../paper/).

## Inputs

| Input | Pin |
|---|---|
| Python | CPython 3.12.10, assertions enabled. Verification uses its standard library. Figure rendering additionally uses [eleven locked packages](../study/figure-requirements.txt). |
| Lean / Lake | Lean 4.28.0 commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, Lake 5.0.0-src+7e01a1b. Toolchain SHA-256 is `ceb3a3f844f7aebf63245e2b51c28d5b0ed38942c19f93cf3febd520302160bd` for Linux x86-64 and `faa0a8213ec81035d1ff3745d6d28e55b9d80de63fb9cd33380cd51b23cfc1aa` for Windows x86-64. [Official archives](https://github.com/leanprover/lean4/releases/tag/v4.28.0) |
| Current formal inputs | Fourteen upstream Lean modules, manifest and toolchain at `4c92f3aea0bd43931001f12f660b43e5d3ccb628`, plus the hash-checked frozen project moments module. [Restored hashes](../formalization/upstream-inputs.sha256) |
| Lake packages | mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and eight transitive commits. Manifest SHA-256 `49427fc8a37dded7c6ed62308a095712c2ffdb6ba6ca4ca51f738928cb5668dc`. [Immutable manifest](https://github.com/xiujiang4/alternating-particle-chains/blob/4c92f3aea0bd43931001f12f660b43e5d3ccb628/lean/lake-manifest.json) |
| Historical numerics | Seventeen SHA-256-checked sources at `3389797a4aac8ed1c65e93c864cfa2305b65359a`. [Input inventory](../study/upstream-files.sha256) |
| Linux CI | The three GitHub actions are pinned by commit. The runner label is `ubuntu-24.04`; its image and system utilities can receive updates. [Workflow](../.github/workflows/verify.yml) |

## Results and exit status

`report.json` is replaced atomically after each stage. It records tier, selected cache mode, source commit and modified status when Git metadata is available, toolchain and package identities when used, per-stage elapsed time, successful compilation count and actual audit status. Full/cold retain `central-axioms.log`, `axiom-sites.json`, subprocess logs and generated files. Raw logs may contain environment-specific paths.

| Exit | Meaning |
|---:|---|
| 0 | All checks selected by this invocation passed. |
| 1 | A check or child process failed. Read the last stage and its log. |
| 2 | Invalid options or unavailable output directory. There may be no report. |
| 130 | Handled interrupt. After a hard stop a remaining `running` report means incomplete. |

The automatic Linux job runs the two-module Lean smoke verification on pushes to main and pull requests. Manual dispatch exposes full and cold. A hosted Linux runner has a six-hour job ceiling and limited disk space. A long run can use a separately provisioned Linux runner with the `gaussian-linux-x64` label on manual dispatch. Its capacity and registration depend on the operator. An exhausted runner is an incomplete verification. [Actions limits](https://docs.github.com/en/actions/reference/limits) · [Hosted runner resources](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
