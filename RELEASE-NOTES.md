# v1.2.0 · Citation & Reproducibility Release

This edition supplies the bilingual manuscripts, immutable proof references and a reproducible verification pipeline for six results on alternating Gaussian chains. Theorem 5 covers six particles for widths 7.99–9 and positive gap floors up to 1/6. Theorem 6 treats the single parameter pair (22, 1/1000).

The release promotes the accepted candidate `0a4fe7b299d85c73f371705ad0d4c51aaf63e5ca`. The Lean proofs, certificate inputs, dependency pins and verification driver match the accepted sources byte for byte. The clean Linux run passed ten stages in 5 h 27 min 25 s and compiled all 1,141 project modules. The final Windows full run was skipped. The two final PDFs carry the v1.2.0 imprint; the numbered mathematics and research credits are unchanged.

The GitHub assets include a self-contained Git bundle, both PDFs, a review packet with notices, release.json and SHA256SUMS.txt. The release tag is the citation target while archive eligibility and permissions are pending. No project-wide license has been selected. [Citation](docs/CITATION.md) · [Rights](THIRD-PARTY.md) · [Reproduction](docs/REPRODUCTION.md) · [Measured results](docs/REPRODUCTION-RESULTS.md)

# v1.0.1 · Exact clusters and global transitions

This release contains the English and Traditional Chinese manuscripts, proof notes, interval certificates, four new Lean declarations, and the scripts and manifests needed to reproduce their outputs. Six numbered results have the same statements and parameter domains as the independently reviewed manuscript.

The revision restores derivations for the Fourier error budgets and rounding bounds, defines the open critical-width question via the infimum of the strict-defeat set, attributes the width-22 trial to its antecedent, and credits the four-site Lean comparison in upstream PR 7. The two PDFs carry the project byline; the Chinese PDF includes a localized phase diagram.

| Release asset | SHA-256 |
|---|---|
| `alternating-gaussian-chains-v1.0.1.zip` — frozen 73-file research distribution | `4fecd3792e47752374062e5340bd06f2f1ed59d25c2132df7c8df97243bcfc86` |
| `paper-en.pdf` — English, 12 pages | `5a38da59d77d1fed8ba65ad78459dd0512e0fae5cf410fedb6ece2380013fd6d` |
| `paper-zh.pdf` — Traditional Chinese, 10 pages | `8cca0438b6400e0e6f03007ed6497a455dd333e8074935a8e5c2a559c8376e3e` |

`THIRD-PARTY-NOTICES.zip` accompanies the research assets. `SHA256SUMS.txt` covers all four payloads. GitHub's automatic source archives represent the standalone repository, including its citation and project documentation. The named research ZIP retains the original frozen bytes. [Reproduction](VERIFICATION.md) · [Response to the referee](study/Response-to-Reviewer.md) · [Rights and attribution](THIRD-PARTY.md)
