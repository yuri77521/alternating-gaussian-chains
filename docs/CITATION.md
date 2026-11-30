# Citing the study and the verification software

**Manuscript.** Independent Research Project (2026). *Exact clusters and global transitions in periodic alternating Gaussian chains with a minimum spacing*. Unpublished bilingual research manuscript, version 1.2.0-rc.1, Git commit `ba7416adbc033ffc7bd09afbe9190931d89d5052` (both language editions and PDFs). For a mathematical claim, add the result number and, when quoting text or a page, the language edition. The project records research coordination by yuri77521 and AI research by OpenAI Codex (GPT-6.2 Astra). [Project roles](../AI-CONTRIBUTIONS.md)

**Software.** Independent Research Project (2026). *Alternating Gaussian chains: proofs, certificates and reproduction software*, version 1.2.0-rc.1. The quick, full and cold verification driver with concurrent Lake scheduling is at Git commit `46c6098f56a797f8a71bd933eb820f65b5c3429f`. To cite the full candidate, include the `git_commit` from the supplied `release.json`, which identifies the evidence and reports as packaged. A clean checkout restored from that bundle returns the same value from `git rev-parse HEAD`. The accompanying SHA-256 manifest identifies the distributed bytes. For a proof, add the Lean declaration and use its commit permalink in the theorem index. For a rerun, also identify the verification mode and its report. [Theorem index](THEOREM-INDEX.md)

The [BibTeX file](../CITATION.bib) has separate keys for the manuscript and software. The [CFF record](../CITATION.cff) describes the software and names the paper as the preferred scholarly reference. Its project-name credit follows the previous edition. The repository URL locates the public project. At preparation these candidate commits existed on the local release branch and could be read from the supplied Git bundle. The public `main` still pointed to v1.1.0. The commit hashes suffice for local citation and verification without a public RC tag or DOI. A public RC and an academic deposit are pending.

| Object actually consulted | Version to cite |
|---|---|
| Original manuscript and historical reproduction package | v1.0.1, public revision [9a1909592c7131c12ddc176fbe153e442fbe0362](https://github.com/yuri77521/alternating-gaussian-chains/tree/9a1909592c7131c12ddc176fbe153e442fbe0362) |
| First release with six numbered results formalized | v1.1.0, [05f75bce036b3b399c4b6df8eadaabfbe52ff6b5](https://github.com/yuri77521/alternating-gaussian-chains/tree/05f75bce036b3b399c4b6df8eadaabfbe52ff6b5) |
| Revised bilingual manuscript, figures and PDFs | 1.2.0-rc.1, manuscript commit `ba7416adbc033ffc7bd09afbe9190931d89d5052` |
| Quick, full and cold verification driver with concurrent Lake scheduling | Driver commit `46c6098f56a797f8a71bd933eb820f65b5c3429f`, path `scripts/verify.py` |
| Complete RC bundle and its run reports | 1.2.0-rc.1, plus the `git_commit` recorded in the accompanying `release.json` |
| Definition, theorem, code or experiment from an earlier study | The original work and its revision in the [source index](../study/SOURCES.md), together with this study if both are used |

When a final release exists, cite its published version permalink and actual date. If a repository accepts a deposit, verify that its version DOI resolves to the intended files before adding it to the citation metadata. A draft identifier has no public resolution. [DataCite DOI states](https://support.datacite.org/docs/doi-states)
