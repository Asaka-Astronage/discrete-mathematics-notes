# A dimension-free gap for independent stopping pairs

Let $X_1,X_2$ be independent, finite-entropy random variables in $\mathbb Z^d$. Write $H_i=H(X_i)$, $B=X_1-X_2$, $k=H(B)-(H_1+H_2)/2$ in nats, and $p_i^*=\max_x\Pr(X_i=x)$. Suppose $k>0$ and the point-mass comparison in the entropic stopping condition holds:
$$k\le\frac{\eta}{2}(H_1+H_2),\qquad 0\le\eta\le\frac19.$$
Then **at least one $p_i^*$ is strictly below $0.9$, and $k>19/1200$**. The distributions may differ, and the constants are independent of $d$. For iid inputs the previously obtained lower bound is stronger, $k>0.0754$. [Iid case and sign test](../stopping-and-stability/zero-and-gap.md)

### Proof

Write $d[X;Y]=H(X-Y)-(H(X)+H(Y))/2$ using independent copies. Set $d_{ii}=d[X_i;X_i]$. The entropic Ruzsa triangle inequality gives $d_{ii}\le2k$. For three iid draws $U,V,T$ from one marginal $\mu_i$, test conditional Pinsker for $I(U-V;V)=d_{ii}$ with the sign of $U-V$ in lexicographic order. Its mean vanishes. Conditional on $V$, the square of its mean is the expected product of the two signs with common subtrahend $V$. Averaging over the three choices of subtrahend gives zero if all three draws agree and $1/3$ otherwise, including two-way ties. Thus
$$2k\ge d_{ii}\ge(1-\sum_x\mu_i(x)^3)/6\ge(1-(p_i^*)^2)/6.$$

It remains to rule out two heavy atoms. For a marginal $X$ put $t=1-p^*$. The heavy-atom estimate of Green–Manners–Tao, §5 equation (5.9), gives
$$d[X;X]\ge(1-t)H(X)+t h(t)-2t(1-t)\log2-h(t^2),$$
where $h$ denotes binary entropy. For $0<t\le1/10$, subtract $H(X)/3$ and use $H(X)\ge h(t)$. The difference is at least $(2/3)h(t)-2t\log2-h(t^2)$. Dividing by $t$ and using $h(t)\ge t[\log(1/t)+1-t]$ and $h(t^2)\le t^2[2\log(1/t)+1]$ bounds it below by
$$(2/3-2t)\log(1/t)+(2/3)(1-t)-2\log2-t.$$
This decreases on the stated interval and is positive at $1/10$. At $t=0$, $H(X)=d[X;X]=0$. If both largest atoms were at least $0.9$, then $H_1+H_2\le3(d_{11}+d_{22})\le12k$. The stopping comparison would give $k\le2k/3$, contrary to $k>0$. Applying the first estimate to the lighter marginal gives $k>(1-0.9^2)/12=19/1200$. The argument applies to an exact necessary condition. A finite sample satisfying selected tests need not satisfy the full stopping condition. [Green–Manners–Tao](https://arxiv.org/abs/2306.13403) · [Gowers–Green–Manners–Tao, §3](https://arxiv.org/abs/2311.05762)

A second argument splits the difference entropy according to which draws hit the largest atoms. [Direct proof](direct-proof.md)

### Finite comparison tests and a rejected candidate

Of 211 recorded rows, 84 passed the comparisons implemented for that row, including one zero-distance row. The shorter test suite used for long arrays omits several comparisons. The acceptance threshold is −10⁻⁹ for the worst slack. The diagnostic critical parameter omits some constraints and does not by itself decide acceptance. For a point mass the raw diagnostic is about −0.19, while the deposited zero-distance row uses the exact trivial comparison. Among the 59 iid rows flagged in the review that passed the atom and four information tests but failed another test, 52 failed the specified two-sided smoothing test. The remaining worst comparisons use core conditioning (five) and residue conditioning (two). Rows without the four information measurements must be excluded from this count. In the two-scale Gaussian example, $w=8$ passed the implemented tests. Product rows test coordinatewise comparisons. A passing row certifies only the reported finite list. [211 rows](comparisons.csv) · [Test implementation](stopfilter.py)

A separate search found a truncated law with ratio $\delta_{\rm KB}(X,X)/(\eta k)=1.327629\ldots$ that passed its original comparisons at $\eta=1/9$. Give each independent copy of $X$ the label $L$ taking three values for $x<-38$, $|x|\le38$, and $x>38$. For independent labeled inputs, the stopping comparison requires $d[X_1\mid L_1;X_2\mid L_2]\ge k-\eta[I(X_1;L_1)+I(X_2;L_2)]/2$. For these deterministic labels the slack becomes
$$H(B,L_1,L_2)-H(B)-(8/9)H(L).$$
Outward-rounded interval arithmetic puts it between **−0.005630615989 and −0.005630615987 nats**. The same law therefore fails this additional necessary condition. Here $k=0.3741977717380$, $H(L)=0.0700980241320$, and the conditional distance is about $0.3607784864016$. The certificate specifies the exact decimal-parameter model, supports of radii 74 and 111 and normalized weights. The other search candidates need their own tests. [Interval calculation](tail_certificate.py)

### Scope of the other deductions

- If the full stopping inequality holds, comparison with two copies of either marginal gives $(1-\eta)k\le d_{ii}\le2k$. Also $|H_1-H_2|\le2k$. These inequalities compare entropies and distances. The marginals can have different laws.
- Adding a noise $Y$ independent of the whole pair yields $H(B+Y)-H(B)\ge(1-\eta)[H(X_1+Y)-H(X_1)]/2$. For continuous laws with the regularity for de Bruijn's identity, applying it in every rank-one covariance direction gives $J(B)\succeq(1-\eta)J(X_i)/2$ for Fisher information matrices. In one dimension Stam's inequality places the Fisher information ratio between $(1-\eta)/(1+\eta)$ and its reciprocal. With finite differential entropies and positive definite covariances, apply simultaneous smoothing by independent Gaussian noises of covariance $T=\mathrm{Cov}(X_1)+\mathrm{Cov}(X_2)$. Gaussian maximal entropy gives $(1-\eta)k\le(d/2)\log3+\eta D(B)$, where $D$ is the relative entropy to the Gaussian of matching mean and covariance. Data processing gives $D(B)\le D(X_1)+D(X_2)$.
- If the point-mass comparison has an additive error $\varepsilon$, the heavy-atom proof gives $k\le3\varepsilon$ when both marginals are heavy. Hence $k>3\varepsilon$ suffices for the same conclusion. The proposed quantitative route to a convex progression still requires a comparison with a Gaussian, control of the original pair from a stopping pair, a discrete Gaussian-to-progression estimate, control of approximate minimizers, and a covering estimate. Its starting functional is $(1+2\eta)k_0$ before approximation. A four-input label cost controls a defect for two copies of $B$ in the indicated comparison. The proposed inference to the defect of $(X_1,X_2)$ was withdrawn. Neither equivalence with an unrestricted-rank assertion nor a need for a relative defect threshold follows from the finite tests. [Raghavan, Question 1.2 and Conjecture 1.5](https://arxiv.org/abs/2512.11217)

### Reproduction and review

Run from this directory using Python 3 with NumPy and mpmath. The first script compares direct enumerations for seven iid rows and six Gaussian controls with the deposited table and runs independent heavy-atom checks. The second verifies the rejected candidate. The third reproduces the original heavy-atom numerical tests. To regenerate the 211 numerical rows, run the last command in a scratch working directory with the script's absolute path. It writes a JSON file there. For this release all 211 rows were regenerated and all deposited columns were compared by row identifier. The archived comparison ratio includes the self-comparison as its starting value, so a value of one alone gives no Gaussian witness. Upper bounds on the four-coordinate label cost and its original-pair analogue have different inputs.

```sh
python independent_checks.py
python tail_certificate.py
python gapcheck.py
python run_tables.py all
```

Four Lean files verify auxiliary steps. Run each with `lake env lean /path/to/File.lean` from a Mathlib checkout. All five declarations were recompiled with Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Their axiom reports contain only standard Mathlib axioms. The full gap theorem remains a paper proof. [Integer sum/difference injection and parity](lean/Hadamard.lean) · [Sum of cubes](lean/Cube.lean) · [Free uniform entropy calculation](lean/FreeUniform.lean) · [Binary entropy estimate](lean/BinaryEntropy.lean)

Grade C supporting note. An independent ChatGPT mathematical review accepted the stated gap and identified the conditioning counterexample. A separate Claude Opus audit checked the scope and the attribution to GMT. The gap is a short explicit corollary of prior inequalities. Priority is unclaimed. There is no external referee report or deduction of a lattice PFR theorem.
