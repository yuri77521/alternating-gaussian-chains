# Numerical replay on Linux

All eleven groups in the frozen paper driver completed in a fresh Linux container on 30 November 2026 (Hong Kong time). The strict comparison matched all 268 proof-bearing lines. A second run regenerated the finite data accompanying the Lean development. Both phase diagrams reproduced pixel for pixel. Five exploratory transcripts and both PNG file digests differed from the original Windows output. [Machine-readable receipt](../reports/numerical-linux.json)

## Inputs and environment

The source came from a Git archive of commit `05f75bce036b3b399c4b6df8eadaabfbe52ff6b5`. A new Debian 12.11 container ran the official CPython 3.12.10 image mirrored at public ECR. It had a quota of one CPU, 2 GiB of RAM and an empty working directory. The container shared the host's WSL2 kernel. This automated rerun was conducted during RC preparation. The receipt records the CPU, kernel, image digest, filesystem capacity, fonts and package hashes. [Reference inputs](../study/upstream-files.sha256)

The driver verified all 73 package files and fetched the 17 historical upstream inputs at commit `3389797a4aac8ed1c65e93c864cfa2305b65359a`, verifying each SHA-256. Python used its standard library for the numerical certificates. The two plots used fresh Linux wheels for all eleven pinned packages and fresh, hash-checked Noto fonts. The run started without prior numerical output or project build products. [Plot dependency versions](../study/figure-requirements.txt)

## What was recomputed

| Calculation | Observed result |
|---|---|
| Master six-site verifier | All 15 programs and 16 executable appendices finished. The 243-line transcript matched, with SHA-256 `ac7495164047f392cd28b5f4bdbf416320c23b950159bfc1b42ccbcfb3ddcfb7` after LF normalization. |
| Additional witnesses and rounding | All three supplementary witnesses finished. Their 21 proof-bearing lines matched. Both rounding transcripts matched, two lines each. |
| Complete experiment logs | All eleven groups exited 0. Six full normalized logs matched. Five differed (`mesh-and-seeds`, `search-9`, `search-825`, `search-85`, `search-875`). For example, the mesh minimum energy difference at floor 0.125 was about −8.78 × 10⁻¹⁷ on Linux and −7.43 × 10⁻¹⁷ in the archived run. Search counts and some selected rational trial points differed. |
| Strip certificates | The three regenerated slabs contained 6,068, 40,740 and 39,056 nodes. The generator checked the stored packets, Lean proof-page source, ten root witness rows and associated strip inputs. The master verifier also replayed 32 phase-width derivative slabs. |
| Width 22 at floor 1/1000 | Regeneration covered twelve trees, 5,638 nodes and 1,080 distinct signed-block queries, including six local leaves of type 3111. The two-tree route selected 1,055 relevant claims. The scalar-score node check passed. |
| English and Traditional Chinese plots | Both figures independently recomputed the root brackets for their 33 sampled widths. Each decoded 1802 × 816 RGBA image matched all 1,470,432 archived pixels. The PNG files had different SHA-256 values. The receipt records each pair of digests. |

The strict checks compare rational witnesses, enclosure outputs and certificate coverage. The exploratory searches use floating-point descent and may visit different points. Kernel checking of the mathematical link between the finite certificates and real configurations belongs to the Lean build. [Frozen comparator](../study/reproduce.py) · [Certificate replay](../formalization/replay_certificates.py) · [Build and axiom evidence](REPRODUCTION-RESULTS.md)

## Bilingual PDF cross-check

The same Linux container downloaded the official Tectonic 0.17.0 musl binary, verified its distribution digest and obtained the v33 resources from an initially empty TeX cache. The historical articles reproduced byte for byte. The current paper builder then compiled both candidate editions, checked the v33 content identifier and agreed on 27 labels and eleven citations. The final candidate pass used `--only-cached` and the regenerated PDFs matched both Windows candidate files byte for byte. For this comparison the builders embedded the fixed PNGs distributed in the archive. The separate plot calculation above compared the regenerated images. [Candidate builder](../paper/build.py) · [Hashes and build inputs](../reports/numerical-linux.json)

## Repeat the comparisons

In a fresh CPython 3.12.10 environment, run the following from the repository root. The work directory must be outside `study/`. The second command rechecks the same restored upstream inputs and regenerates the Lean candidate data.

```sh
python -B study/reproduce.py numeric --work-dir ../chain-numeric
python -B formalization/replay_certificates.py --work-dir ../chain-numeric
python -m pip install -r study/figure-requirements.txt
```

To reproduce the exact plot comparison, run this Python snippet from the same directory. It exits with a failure if either image differs at any pixel. Each printed digest identifies the newly generated PNG bytes. The wider [reproduction guide](REPRODUCTION.md) covers the proof build.

```python
from hashlib import file_digest
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from PIL import Image

work = Path("../chain-numeric").resolve()
builder = runpy.run_path(str(work / "manuscript/paper/build_papers.py"))
with TemporaryDirectory() as temp:
    fonts = Path(temp) / "fonts"
    builder["stage_fonts"](fonts, None)
    for lang, name in (("en", "width-strip.png"), ("zh", "width-strip-zh.png")):
        output = work / "results" / name
        subprocess.run([sys.executable, "-B", str(work / "code/plot_six_site_width_strip.py"),
                        "--output", str(output), "--language", lang, "--font-dir", str(fonts)],
                       check=True)
        reference = work / "research/six-site" / name
        with Image.open(output) as actual, Image.open(reference) as expected:
            if actual.size != expected.size or actual.convert("RGBA").tobytes() != expected.convert("RGBA").tobytes():
                raise SystemExit(f"Pixel mismatch in {name}")
        with output.open("rb") as data:
            print(file_digest(data, "sha256").hexdigest(), name)
```
