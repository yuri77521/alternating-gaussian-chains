# Lean trust audit for v1.2.0-rc.1

This audit answers two questions. Which axioms occur in the proofs of the six public results and their audited dependencies? Which mechanisms occur in the project's proof sources? The source baseline is [v1.1.0 at 05f75bc](https://github.com/yuri77521/alternating-gaussian-chains/tree/05f75bce036b3b399c4b6df8eadaabfbe52ff6b5). The [theorem index](THEOREM-INDEX.md) identifies the statements for mathematical review.

## Live queries on 30 November 2026

| Query set | Scope | Result |
|---|---|---|
| Public audit | 62 declarations in [Axioms.lean](../formalization/Axioms.lean), including the six numbered results and supporting statements | All 62 reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The new Lean process exited 0. Its [transcript](../reports/axioms-public.txt) matches the v1.1.0 transcript after line-ending normalization. |
| Every source query | 264 occurrences of `#print axioms` in 113 materialized modules, including central queries, module-local queries and restored upstream inputs. There are 223 distinct declarations. | The aggregate Lean process exited 0. Of 264 responses, 253 reported all three standard axioms, six reported `propext` and `Quot.sound`, and five reported `propext` alone. The [machine-readable report](../reports/axioms-all-sites.json) associates each original module and line with its response. |

The 264 sites comprise the 62 public commands, 166 more commands in 100 other tracked modules, and 36 commands in 12 restored modules. All figures in the second row count **query sites**. A declaration queried both in its own file and in the public audit contributes two observations. The three reported principles are propositional extensionality, classical choice and quotient soundness. The kernel's type theory, reduction rules and implementation also underlie these proofs.

**How the second run was assembled.** For each original query, its source module, line number and spelling were matched to the name at the same line in that module's existing Lake trace. This resolves namespace-relative names. The [query driver](../reports/axioms-all-sites.lean) imports the relevant modules and submits all 264 fully qualified names to Lean in source-file order. Every new response was matched to its requested name and compared with the corresponding trace. Missing, repeated or unexpected response rows break this comparison. The trace served to resolve the names and as a separate comparison target. The axiom lists in the report were parsed from the new process. Lean's [implementation at the toolchain commit](https://github.com/leanprover/lean4/blob/7e01a1bf5c70fc6167d49c345d3bf80596e9a79b/src/Lean/Util/CollectAxioms.lean) follows the dependencies of declarations in the loaded environment.

## Inputs and cache boundary

The machine ran Lean 4.28.0 for Windows x86-64, compiler commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`. Both query runs imported existing project and dependency objects. They compiled zero project modules. An object and a Lake trace were present for every one of the 1,141 declared build roots.

The 1,126 tracked Lean sources in that cache matched both the working candidate and their individual v1.1.0 Git blobs byte-for-byte. Fourteen additional Lean sources matched [the upstream snapshot](https://github.com/xiujiang4/alternating-particle-chains/tree/4c92f3aea0bd43931001f12f660b43e5d3ccb628/lean). The remaining source, [AlternatingMoments.lean](https://github.com/yuri77521/alternating-gaussian-chains/blob/9a1909592c7131c12ddc176fbe153e442fbe0362/study/research/exact-clusters/AlternatingMoments.lean), matched the frozen study blob. The pool of 1,141 file names equalled the Lake root set. The source-inventory digest in the JSON is SHA-256 of sorted records `<file SHA-256>  <module>.lean\n`, sorted by module name, encoded as UTF-8 with LF line endings.

The Lake configuration matched the candidate byte-for-byte. The toolchain file and Lake manifest matched their pinned Git blobs. All nine dependency checkouts had the expected Git commit and clean tracked files. The report records the nine revisions and the manifest digest. These checks authenticate source inputs. The warm runs still rely on the integrity of historical compiled objects, the installed Lean toolchain and the operating environment. A fresh project-source build is a separate test with its own [reproduction record](REPRODUCTION-RESULTS.md).

## Source-level screen

The text scan covered all 1,141 materialized Lean sources, including the 14 imported upstream sources. It skipped line comments, nested block comments and strings. The interpolations in the three formatted strings in `BandCheckPackets.lean` were also inspected. They print indices and counters. The scan found zero occurrences of the screened proof holes or trust-changing constructs, including `sorry`, `admit`, `sorryAx`, custom axiom or constant declarations, `native_decide`, native reduction axioms, unsafe code, external implementations and project-defined elaborator commands. The JSON records the precise search expression. This lexical screen applies to the materialized project files. The axiom queries separately follow dependencies into imported libraries for each named declaration.

The scan counted 13,940 plain `decide` and 225,017 `decide +kernel` occurrences. The only option names found were `maxRecDepth`, `maxHeartbeats`, `Elab.async` and `exponentiation.threshold`. These configure elaboration or computation. The Python programs select and regenerate finite data. For the global theorems, the mathematical connection to a continuous domain is supplied by the Lean enclosure, coverage and assembly lemmas. Replay of a Python program and agreement of a hash check different properties. See the [formal consistency audit](FORMAL-AUDIT.md) for the range and limits of each theorem.

## Repeat the queries

In the materialized `formalization` directory of a fully built checkout, run these commands on Windows or Linux. For the private `WORK/source/formalization` tree created by the release verifier, substitute the absolute path to `reports/axioms-all-sites.lean` in the original candidate checkout for the second argument path below.

```sh
lake env lean Axioms.lean
lake env lean ../reports/axioms-all-sites.lean
```

The second file is the versioned inventory used for this audit. The full verification driver also enumerates query sites from the materialized source and reads their compiler messages, so a reviewer can check the inventory against the actual compilation. See the [reproduction guide](REPRODUCTION.md) for a build starting with empty project outputs.
