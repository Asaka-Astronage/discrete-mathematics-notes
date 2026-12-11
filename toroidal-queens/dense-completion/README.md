# Dense partial placements of toroidal line queens

How many queens can be missing before a partial placement on a torus ceases to determine a unique full board? Write $M_d=(3^d-1)/2$ for the number of signed queen directions and $h^*(d,n)$ for the largest initial interval endpoint on which every independent placement has exactly one full completion.

For every $d\ge3$ and prime $p>M_d$, the manuscript proves
$$
M_{d-1}\le H_d\le h^*(d,p)\le M_d-2.
$$
This determines the scale $\Theta(3^d)$ within a factor of three. The lower guarantee begins $4,14,44,134,404,1214$ and holds on every odd side at least three. In dimension three the numerical upper endpoint 11 is exact at $p=11,13,17$, including the two smaller primes outside the sandwich hypothesis. [Manuscript](PAPER.md) · [Typeset PDF](paper.pdf) · [Standalone AMS-LaTeX](paper.tex)

| Board or model | Result |
|---|---|
| Forbidden odd cubes | Deficit at least 5, including $Q_3(25)\le620$ and $Q_3(49)\le2396$ |
| Admissible cubes at 11, 13, 17 | Unique completion through deficit 11. Examples without completion at every deficit from 12 through $n^2-4$, and examples with multiple completions at the last four levels. |
| Full toroidal placements at 17 | The 2,040 previously known affine solutions exhaust all solutions. Minimum one-sided trade volume 272. |
| Side 35 | The residue-shadow bound gives $Q_3(35)\le1215$. |
| Side 25 | Unrestricted $525\le Q_3(25)\le620$. Order-25 periodic maximum 525. Order-five periodic ceiling 615. |
| Small cubes | $Q_3(2),\ldots,Q_3(10)=1,1,4,7,8,19,28,27,52$. |

## Verification

Research manuscript. A final independent Claude review of the assembled paper and verification package accepted it with minor editorial suggestions. No A/B/C grade or separate ChatGPT review was recorded. Journal and OEIS publication status are unconfirmed.

**120 Lean 4 public theorems** across 30 modules, zero `sorry`, zero custom axioms. Lean covers four-hole completion, the Klarner obstruction, the cubic residue bounds and the higher-dimensional guarantee through $M_{d-1}$. The stronger recurrence and its 14-hole endpoint are proved in the manuscript.

**643 LRAT proofs** comprise 22,063,891 proof lines. All 643 archived input/proof pairs were replayed and every CNF regenerated from its geometric reduction. **Two independent hostile audits** cover the Wave 1–2 and Wave 3 results. Counts, file hashes, formalization boundaries and reproducible commands are in the ledger. [Verification ledger](VERIFICATION.md) · [Witness and manuscript check](VERIFICATION_RUN.log)

[Supplementary independent computations and side-25 placement checks](supplement/README.md)

## Contents

| Path | Contents |
|---|---|
| [PAPER.md](PAPER.md), [paper.tex](paper.tex), [paper.pdf](paper.pdf) | Matching manuscript, compilable source and typeset paper |
| [PRIOR_WORK.md](PRIOR_WORK.md) | Prior-art matrix, OEIS searches, Cambridge thesis inspection and outstanding Bell–Stevens library check |
| [VERIFICATION.md](VERIFICATION.md) | Theorem inventory, certificate coverage and full reproduction |
| [OEIS_SUBMISSION.txt](OEIS_SUBMISSION.txt) | Draft sequence entry, with offset and formulas |
| [witnesses/](witnesses/) | 20 coordinate or line-data witnesses and the SHA-256 certificate manifest |
| [lean/](lean/) | Formal proof source and pinned Lean/Mathlib project |
| [scripts/](scripts/) | Package checker, manuscript renderer, finite enumerators, rational relaxation certificates and LRAT regeneration tools |

## Reproduction

From this directory, the following commands verify all lightweight witnesses, reproduce the TeX from Markdown and build the PDF. Python 3.11 or newer suffices for the package checker. Clone the complete repository to resolve the relative links to previously published witnesses and scripts.

```sh
PY=python3
"$PY" scripts/verify_package.py > VERIFICATION_RUN.log
cat VERIFICATION_RUN.log
"$PY" scripts/render_tex.py
tectonic paper.tex
```

To regenerate every CNF and compare it with the bundled manifest, run the following from the same directory.

```sh
PYTHONDONTWRITEBYTECODE=1 QUEENS_CHECK_INPUTS=1 "$PY" scripts/lrat/generate.py
```

The 643 certificates can be regenerated and checked locally. The manifest pins their hashes. The ledger also gives commands for Lean, the side-17 classification, the repair checks and the LP calculations. [Full reproduction](VERIFICATION.md)
