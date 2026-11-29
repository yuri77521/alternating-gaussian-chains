# Alternating Gaussian chains

**v1.2.0-rc.1 · Citation & Reproducibility Release**

Place an even number of alternating positive and negative charges on a circle, repeat the cell periodically, and require every neighbouring gap to be at least $h$. Which configurations minimize the Gaussian interaction energy? Varying the gap floor can change the shape of the minimizing cell even with the period, particle count and interaction width fixed.

[English paper](paper/paper-en.pdf) · [繁體中文論文](paper/paper-zh.pdf) · [Theorem index](docs/THEOREM-INDEX.md) · [Candidate status](docs/RELEASE-STATUS.md)

## Results and limits

| Paper result | What is proved |
|---|---|
| Theorem 1 | Under an explicit width and small-floor condition, all minimizers consist of two packed odd clusters with antipodal midpoints. Under the same width condition, the two-particle conclusion holds for every feasible gap floor. |
| Corollary 2 | An exact series gives the minimum in the locking regime, together with the fourth-order small-floor expansion. |
| Theorem 3 | On the closed face consisting of two packed triples, the two transition thresholds determine every minimizing displacement for $0<q\le17/50$. |
| Proposition 4 | At $s=8$, the centered six-particle configuration changes local stability at the first threshold. Two branches emerge with explicit asymptotic laws. |
| Theorem 5 | For **six particles**, every global minimizer is classified for $7.99\le s\le9$ and $0<h\le1/6$. The proof of the phase-width derivative bound covers $8\le s\le9$. |
| Theorem 6 | At **one parameter pair**, $(s,h)=(22,1/1000)$, all minimizers consist of one packed triple and three singletons. The root determining the gaps and the minimum energy have rigorous enclosures. |

Here $h$ is measured in periods, $s=\alpha L^2$ and $q=\exp(-\pi^2/s)$. The original contributions include exact positive-floor locking and the six-site global classifications. Prior work supplies the model, a four-site counterexample, collision results and trial configurations. Priority comparisons refer to the sources documented in the paper. [Sources and attribution](study/SOURCES.md) · [Current literature audit](docs/LITERATURE-AUDIT.md)

Open questions include the sharp endpoint of general locking and the phase region surrounding the width-22 example. At $h=1/1000$, the onset of strict defeat of the packed face between the studied regimes and coexistence at that boundary remain unresolved. [Discussion in the paper](paper/paper-en.pdf)

## Verify a result

Start from a checkout of the candidate and use CPython 3.12.10. The default quick command checks the versioned proof sources and reruns selected numerical certificates using Python. For a live Lean check, use the quick Lean mode described in the guide. Each run writes its report to a new directory. The guide lists the exact inputs for the full Lean rebuild and the isolated cold run, including how to choose parallelism. Check the recorded outcomes before citing a reproduction. [Reproduction guide](docs/REPRODUCTION.md) · [Observed runs](docs/REPRODUCTION-RESULTS.md) · [Performance](docs/PERFORMANCE.md)

```sh
python -B scripts/verify.py quick --work-dir ../chain-quick
```

The six existing results have Lean declarations in v1.1.0. The formal audit maps each paper statement to the proof that reaches it. The reviewer guide traces a continuous six-site claim from the physical model through the finite checks. The original v1.0.1 paper, scripts and log files are preserved in [the frozen study](study/). [Reviewer guide](docs/REVIEWER-GUIDE.md) · [Formal audit](docs/FORMAL-AUDIT.md) · [Trust audit](docs/TRUST-AUDIT.md)

## Cite

Use the candidate version and its exact commit when referring to these manuscripts or the reproduction software. For a theorem, include its number and the declaration permalink from the index. The project credits yuri77521 for research coordination and OpenAI Codex for AI research. The provenance record describes the extent of human review and the decisions needed before a DOI deposit. [Citation guide](docs/CITATION.md) · [BibTeX](CITATION.bib) · [CFF](CITATION.cff) · [Research roles](AI-CONTRIBUTIONS.md) · [Rights and archiving](docs/RIGHTS-AND-ARCHIVING.md)
