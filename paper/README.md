# Bilingual manuscript · v1.2.0

[English PDF](paper-en.pdf) · [繁體中文 PDF](paper-zh.pdf)

The two editions share their numbered mathematics, tables and equation labels. The [English](paper-en.tex) and [Traditional Chinese](paper-zh.tex) entry points select a language in the shared [article](article.tex). The [introduction and model](model.tex), [conclusions and appendices](evidence.tex) and [bibliography](references.tex) accompany this edition.

The four sections containing the six numbered results are used verbatim from the [frozen manuscript](../study/manuscript/paper). Their source files are `clusters.tex`, `face.tex`, `strip.tex` and `point.tex`. The [figures](../study/research/six-site) are also shared. Use a checkout of the whole repository to rebuild. The frozen [v1.0.1 artifacts](../study) have their own driver.

## Build

Install CPython 3.12.10 and the upstream Tectonic 0.17.0 executable. From the repository root, the same command works in PowerShell and on Linux. Choose a separate output directory.

```sh
python -B paper/build.py --output-dir ../citation-pdfs --keep-logs
```

The builder stages the sources in a temporary directory. It retrieves the two pinned Noto Serif CJK TC fonts and verifies each SHA-256 using the [frozen font manifest](../study/manuscript/paper/build_papers.py). It uses the Tectonic v33 bundle and verifies its resolved content identifier, `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. To work offline, first populate the Tectonic cache and pass both `--only-cached` and `--font-dir PATH` to the same command. The font directory must contain the original regular and bold OTFs. The builder checks all six result numbers, matching reference numbers across editions and LaTeX diagnostics before copying the two PDFs to the output directory.

## Rebuild evidence

The release-candidate runs used CPython 3.12.10, Tectonic 0.17.0 and the fixed timestamp 2026-11-30 00:00 UTC. Two Windows builds from the TeX sources reused the pinned font files and previously downloaded bundle resources. A Debian 12 container fetched the fonts and bundle resources and rebuilt both PDFs from the same sources. The four comparisons (two Windows repeats and two Windows-to-Linux comparisons) matched byte for byte. Both editions resolved 27 labels and 11 bibliography entries. All 24 pages were rendered for layout inspection.

For v1.2.0 the version line on the first page of each edition was promoted from rc.1 to final. Both editions were rebuilt with the pinned tools on Windows. At 75 dpi the remaining 22 pages match the candidate pixel for pixel, and the text comparison differs only in the version string. The following digests identify the final PDFs.

| Edition | Pages (A4) | SHA-256 |
|---|---:|---|
| English | 13 | `93eb0035948a8b46cbc93c7879a65f0ab5d427778fe8ce6516803fa4851926e9` |
| 繁體中文 | 11 | `88b3f51ec5cc931587745cd8199906cd1f203e90499e8b9b04536837033baeab` |

These measurements concern typesetting and artifact identity. The mathematical results have a separate [formal consistency audit](../docs/FORMAL-AUDIT.md).
