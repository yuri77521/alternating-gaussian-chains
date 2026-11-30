# v1.2.0 release record

The release promotes candidate `0a4fe7b299d85c73f371705ad0d4c51aaf63e5ca` and builds on public commit `05f75bce036b3b399c4b6df8eadaabfbe52ff6b5`, the commit tagged v1.1.0. The frozen 73-file study and formal theorem statements remain available in their original versions. The new paper editions live under `paper/`.

The initial inventory found the six proofs, their central axiom transcript, the original paper's numerical replay, pinned upstream revisions and font notices already in the repository. The citation metadata still identified v1.0.1, the public PDFs described the earlier four-declaration supplement, and there was no Linux Actions workflow. The release reuses the proof tree and frozen study, with new manuscripts, verification entry points and observed run records. [Original tree](https://github.com/yuri77521/alternating-gaussian-chains/tree/05f75bce036b3b399c4b6df8eadaabfbe52ff6b5)

## Acceptance evidence

| Question | Where to inspect the evidence |
|---|---|
| Do the six existing statements entail the claims made in both papers, including endpoints and symmetry? | [Theorem index](THEOREM-INDEX.md) and [formal audit](FORMAL-AUDIT.md) |
| Where is each reference from and which contributions have precedents? | [Bibliography and priority](LITERATURE-AUDIT.md), [source register](../study/SOURCES.md) |
| How were the formal claims and their trust boundary checked? | [Trust audit](TRUST-AUDIT.md) |
| Did a new environment recompute numerical certificates, recompile project source, or reuse local objects? | [Independent-environment run record](REPRODUCTION-RESULTS.md) and [numerical replay](NUMERICAL-REPLAY.md) |
| How did parallelism affect wall time and peak memory? | [Performance](PERFORMANCE.md) |
| What can be deposited and attributed, and what requires the project lead's decision? | [Rights and archiving](RIGHTS-AND-ARCHIVING.md) and [contribution record](../AI-CONTRIBUTIONS.md) |

## Final verification results

The clean Linux run at verifier commit `46c6098f56a797f8a71bd933eb820f65b5c3429f` passed all ten stages in 19,644.717 seconds (5 h 27 min 25 s), exit 0. It compiled 1,141 project modules from source, checked the default Lake graph, reran the central axiom audit, validated all 264 query sites from new compilation traces, recomputed paper numerics, regenerated certificate inputs and compared five Lean/Python tables. It used the official Lean binary and downloaded third-party mathlib artifacts. The final Windows full build was skipped at the project lead's request. [Cold run](../reports/cold-linux.json) · [Windows full status](../reports/windows-full-status.json)

- The six mathematical statements use the v1.1.0 proof sources. The original 73-file ZIP was rebuilt during this audit and its SHA-256 matched the published digest, `4fecd3792e47752374062e5340bd06f2f1ed59d25c2132df7c8df97243bcfc86`.
- Both candidate PDFs reproduced byte for byte on Windows and Debian. The 27 labels and 11 reference numbers agree across the two editions. [Paper build record](../paper/README.md)
- A fresh Debian run matched all 268 strict proof-output lines. All 11 numerical groups completed. Five exploratory transcripts differed, and the regenerated phase plots matched every pixel while their PNG digests differed. [Numerical run receipt](../reports/numerical-linux.json)
- The cached quick command completed on Windows in 582.25 seconds. It validated all 4,085 Lake targets and queried the central declarations against 1,141 prebuilt modules. [Cached quick receipt](../reports/quick-warm-windows.json)
- Both live axiom audits completed on source-matched prebuilt objects. All 264 sites in the materialized project were queried and only the three standard axioms occurred. [Trust audit](TRUST-AUDIT.md)
- The final CI command ran in a fresh Debian container in 167.922 seconds. It compiled both modules from zero project objects and checked all six selected axiom queries. Process sampling observed two compilers running concurrently for at least 9.472 seconds. [Linux command](../reports/linux-ci-command-scheduled.json) · [Scheduler observation](../reports/linux-ci-scheduler-observation.json)
- CFF passed its versioned schema and both bibliography entries parsed. The release citation uses the v1.2.0 GitHub tag. Any DOI deposit requires a separate rights decision and authorization. [Citation](CITATION.md)

## Local release assets

From a clean checkout of the v1.2.0 tag run the packager into a new sibling directory. The bundle preserves the exact reviewed sources and their Git history. The package provides both PDFs, a review packet with font notices and reports, a machine-readable source revision, and SHA-256 digests. Extract the bundle when following repository links in the review materials.

```sh
python -B scripts/package_candidate.py --output-dir ../chain-1.2.0-assets
python -B scripts/package_candidate.py --verify-dir ../chain-1.2.0-assets
cd ../chain-1.2.0-assets
git clone alternating-gaussian-chains-1.2.0.bundle chain-1.2.0
git -C chain-1.2.0 rev-parse HEAD
```

The release acceptance restores the bundle into an empty directory with networking disabled in the test container, checks Git object integrity and compares both restored PDFs with the standalone assets. The detached restore receipt identifies the commit and the SHA-256 of the manifest. The Lean toolchain and external proof inputs are acquired separately when following the reproduction guide.

Compare the restored HEAD with `git_commit` in `release.json`. Verify digests against the manifest obtained with this release. Git can serialize equivalent bundles differently across versions. Independent evidence requires the verification runs described in the [guide](REPRODUCTION.md).

## Publication and remaining research questions

A DOI requires an eligible deposit, verified redistribution rights and an accountable creator. Eligibility inquiries for the complete source work at Zenodo and the computational dataset at Harvard Dataverse are the current archival priorities. OSF Registries is deferred. The project lead controls formal authorship, component licenses and the file inventory for any deposit. An external Lean run is not a prerequisite for the GitHub release. The citation materials use the source revision and version until an authorized deposit is accepted. [Rights and deposit eligibility](RIGHTS-AND-ARCHIVING.md)

Open mathematical questions include the sharp general locking endpoint, the boundary of strict packed-face defeat at fixed gap floor and possible coexistence there, and an explicit phase region around the isolated width-22 result. These remain open in both editions.
