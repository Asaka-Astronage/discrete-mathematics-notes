# Stopping and stability for lattice entropy

| Result | Verification |
|---|---|
| Exact zero of the signed conditional informations forces point masses on a countable integer lattice under the stated independence hypotheses. The support-component argument also gives a zero-cost label for a countable triple. | Paper proofs reviewed by ChatGPT. [Hypotheses and proofs](zero-and-gap.md) |
| For integer iid dust of total mass $t$, the optimized label cost satisfies $R/k=O(t)$. At GGMT stopping parameter $1/9$, a positive iid example must have $p_*<0.74$ and $k>0.0754$ nats. | Corrected paper bounds, independent ChatGPT review and four independently enumerated laws. [Proofs](zero-and-gap.md) · [34 comparison rows](stopping.csv) |
| A reflection-closed two-input comparison reduces a distance bound to a sum/difference defect. The corresponding continuous Gaussian quadratic ratio lies in $[1/2,7/12]$. | Paper calculation and independent Claude review. Lattice eigenvalue scans and optimized comparisons are numerical. [Argument](perturbations.md) · [130 comparisons](comparison.csv) · [24 Hessian measurements](hessian.csv) |
| At uniform odd-cycle bases each of the six conditional informations has the same quartic coefficient. For continuous iid Gaussians the largest ratio of the quadratic coefficients $m_2/(\sum J)_2$ after removing the tangent directions is $1/6$. Unequal widths give a different inequality. | Paper calculation, separate Claude review and independent checks using Fourier enumeration and Hermite projections. [Formulas and limitations](perturbations.md) · [703 perturbation rows](perturbations.csv.gz) |

Grade C research notes. The exact-zero tests and finite computations cover the indicated hypotheses, families and perturbation orders. A quantitative lattice PFR theorem, global stability of the optimized label, priority and formal verification remain open here. The earlier qualitative projection theorem has its own [proof and review record](../projection-theorem/README.md).

## Reproduction

Use Python 3 with NumPy and SciPy. Programs that write numerical JSON place it in the current working directory. From this note's directory, use a fresh output directory for each family of tables. The following independent checks print results to standard output.

```sh
src="$PWD"
workdir=$(mktemp -d)
cd "$workdir"
python "$src/check_stopping.py"
python "$src/parity_tilt.py" 1.2 90
python "$src/parity_tilt.py" 1.5 100
python "$src/discrete_hessian.py"
python "$src/hermite_modes.py"
python "$src/odd_cycles.py"
python "$src/unequal_widths.py"
python "$src/rare_mixture.py"
```

For the 34 stopping rows run `python "$src/stopping_table.py" all`. Three product rows use entropy additivity. The four-row check uses its own enumeration. The [fibre test](fibre_test.py) replaces each input law by the normalized square of its mass function, the conditional law on the zero-difference fibre. Its last column is the violation of the necessary stopping inequality at $\eta=1/9$. In the 130-row comparison table, optimized quantities are upper bounds from the candidates searched. Run `pair_sweep.py` to generate the 79 base rows and 51 additional pair rows. The program imports the initial sweep and writes the combined result to `numbers.json`. Run `hessian.py` to generate its 24-row table. The decimal programs `tilt_hp.py` and `tilt_star.py` take a width and precision, in that order. Blank ratio fields denote zero or numerically unresolved denominators.

For the 703-row table, in a separate output directory run the following sequence. The integer argument selects the number of worker processes. Gaussian truncation, finite differences and near-zero coefficients affect this table. Blank coefficients are unresolved at the adopted threshold, and flagged Hermite fourth-order fits are unstable.

```sh
python "$src/gaussian_table.py" light 1
python "$src/gaussian_table.py" heavy 1
python "$src/suite_rows.py"
python "$src/period_four.py"
python "$src/combine_perturbations.py"
python "$src/finish_perturbations.py"
```

[Independent marginals, the gap 19/1200, a three-cell rejection and auxiliary Lean proofs](../nonidentical-stopping/README.md).
