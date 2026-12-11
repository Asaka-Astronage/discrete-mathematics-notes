# Unique completion, exact small boards, and residue bounds for toroidal queens

Integrated manuscript on dense completion, including the side-17 classification and the improved side-25 upper bound of 620. [Paper, Lean proofs and certificate checks](../dense-completion/README.md)

On the board $(\mathbb Z/n\mathbb Z)^d$, an independent placement meets each signed queen line in at most one point. Write $Q_d(n)$ for its largest possible size and $h=n^{d-1}-|S|$ for the deficit of a placement $S$.

| Result | Evidence |
|---|---|
| Every independent placement with $h\le 2^{d-1}-1$ has a unique full completion when $d\ge3$ and $n\ge3$. For all $n\ge2$ the uniform guarantee is $2^{d-1}-2$, sharp at side two. Sharpness for $n\ge3$ is open in general. | [Proof by forcing a point in a thin slice](exact-boards/proof.md) |
| At sides 11 and 13 in dimension three, the initial interval of unique completion ends at deficit 11. The minimum one-sided sizes of full-solution trades are 110 and 156. | [Dense-layer proof and explicit obstructions](exact-boards/proof.md#3-exact-completion-thresholds-and-trades-at-sides-11-and-13) |
| The exact values of $Q_3(n)$ for $n=2,\ldots,10$ are $1,1,4,7,8,19,28,27,52$. In particular the maximum decreases from side eight to side nine. | [Placements and upper-bound arguments](exact-boards/proof.md#5-exact-small-boards) |
| At side 25 the unrestricted bounds proved here are $525\le Q_3(25)\le621$. The maximum is exactly 525 within the class invariant under a translation of order 25, and within the variable-slope layer class specified in the proof. | [Quotient reductions and finite checks](exact-boards/proof.md#6-the-order-25-cube) |
| A residue-count inequality gives $Q_3(35)\le1215$. Signed integer weights can pass translated line tests with bounded deficit on infinite families of boards. The Fourier relaxation at side 25 has value 625. | [Residue inequality, signed examples and exact Fourier certificates](residue-bounds/proof.md) |

The first paper also treats abstract families of missing lines. For prime sides $p\ge5$, pairwise compatibility suffices at mass at most three. The first failure at mass four is established at side five. These examples concern the weaker abstract problem. Williams’s general deficit conjecture remains open.

## Verification and prior results

These are working proofs. A separate Claude review of both manuscripts returned *minor revision*. An independently written checker verified 45 witness files. Separate SAT encodings reproduced the exclusions at sides 7, 8, 10 and in the slope-two quotient at side 25. The review requested qualifications on sharpness and priority. The SAT evidence in this release consists of rerunnable encodings, solver checks and case counts. No formal A/B/C grade, separate ChatGPT review, or Lean verification of these proofs was recorded in this release. [Independent verification source](verification/independent_audit.py) · [Recorded case counts](verification/split-results.txt)

The full-size criterion is due to Halberstam, Lee and Schildkraut. Williams gives the odd planar one-hole lemma and earlier deficit bounds. Potapov's trade bound gives uniqueness conditional on existence. Britz, Cavenagh and Sørensen cover related axis-only Latin completions. Allison, Yee and McGaughey previously classified the full boards at 11 and 13. The higher-dimensional side-five upper bound uses Lovász’s pentagon theorem. Priority for the new partial-board statements and finite table remains unconfirmed. [Halberstam–Lee–Schildkraut](https://arxiv.org/abs/2611.14754v1) · [Williams](https://arxiv.org/abs/2404.18237v4) · [Potapov](https://arxiv.org/abs/1104.1295) · [Britz–Cavenagh–Sørensen](https://doi.org/10.37236/4726) · [Allison–Yee–McGaughey](https://www.allisons.org/ll/AlgDS/Recn/Queens3D/) · [Lovász](https://doi.org/10.1109/TIT.1979.1055985)

## Reproduction

Use Python 3 with NumPy and SciPy installed. The SAT checks require Kissat and CaDiCaL on PATH. The optional exchange search uses a C++17 compiler. Run the following from this directory, with Python assertions enabled.

```sh
(cd exact-boards && python3 verify_results.py && python3 verify_small.py 7 && python3 verify_small.py 8 29 && python3 check_ten.py 53)
(cd residue-bounds && python3 verify_bounds.py && python3 verify_hls.py && python3 verify_phantoms.py && python3 verify_lp.py)
(cd verification && python3 independent_audit.py)
```

The manuscripts list the additional commands for each finite proof. For the independent split encodings, run the following in `verification/`. Every case in each group must return UNSAT (solver exit 20).

```sh
python3 sat_split2.py n7 2
python3 sat_split.py n8 2
python3 sat_split3.py 2
python3 sat_split.py q25 2
```
