# Two-law thresholds on prime vector spaces and odd prime powers

On the eight groups $\mathbb F_p^n$ with $p=7,11,13,17$ and $n=2,3$, none of 24,428 local fits improved on the observed one-dimensional threshold by more than $10^{-6}$. A separate calculation gives a conditional lower bound on the true threshold for groups annihilated by an odd prime power. The numerical searches give upper bounds by exhibiting competitors. The lower bound uses a theorem stated in a preprint.

## Threshold witnesses

For independent draws, let $d(X,Y)=H(X-Y)-(H(X)+H(Y))/2$, in nats. With references $a,b$ and competitors $x,y$, set $k=d(x,y)$, $D=d(a,x)+d(b,y)$ and $A=\min_{H\le G}(d(a,U_H)+d(b,U_H))$. Here $U_H$ is uniform on $H$. A witness with $A>D$ and $k>0$ beats the best zero-distance pair once $\eta>k/(A-D)$. Let $\eta_0(G)$ be the infimum of these witness thresholds. [Definitions and earlier bounds](../odd-order-search/README.md)

| Prime | Best on the line | Best in dimension 2 | Best in dimension 3 | Completed fits in dimensions 2 and 3 |
|---:|---:|---:|---:|---:|
| 7 | 1.000000 | 1.000000 | 1.000000 | 4,797 + 3,079 |
| 11 | 0.685127 | 0.685130 | 0.685140 | 3,482 + 2,689 |
| 13 | 0.588078 | 0.588078 | 0.588087 | 3,498 + 2,822 |
| 17 | 0.479051 | 0.479058 | 0.479058 | 3,440 + 621 |

The line values are finite-search benchmarks. Embedding a line already makes its witnesses available in higher dimension. The small positive differences in the table measure the accuracy of local optimization. The dimension-two and dimension-three columns use the families that reached the line benchmark within 0.001 on the $p=11$ calibration. They accounted for 22,470 fits. The random control missed that calibration. The table of all families includes it. The count below the line threshold uses terminal scores rounded to six decimals and a tolerance of $10^{-6}$. A lower bound uniform in the rank remains open here. [Full-precision witness components, family summaries and probability vectors](thresholds.json.gz)

The search included Gaussians supported on lines, linear images of products, projected and correlated Gaussians, subgroup mixtures, uniform subsets, random laws and competitors with specified laws equal. Eighty-eight perturbations of line solutions across five groups did not improve the benchmark by $10^{-6}$. Other competitors came close while staying far from a product. For example, in $\mathbb F_{17}^2$ a quadruple gives 0.47907948. For each of its four laws the least total variation distance to the product of its own marginals, over complementary lines, exceeds 0.1720. A reduced trial in $\mathbb F_{11}^4$ gave 0.689741 from eight fits and 90 raw evaluations. [Families](families.py) · [Product check](geometry.py)

A separate 180-second search on each of two prime cycles returned 0.257693 on $\mathbb Z/59$ and 0.215153 on $\mathbb Z/101$. Both winners came from polishing the Gaussian initialization. The archive gives the laws after normalizing the eight-decimal coordinates saved by that run, alongside its original threshold. The order-59 result is above the earlier 0.257568364.

## A conditional bound independent of rank

Let $q$ be an odd prime power, let $G$ be finite abelian and assume $qG=0$. Shmalo's Theorem 1 asserts that for each $X$ there is a subgroup $H$ with $d(X,U_H)\le C_d d(X,X)$, with $C_d=1+1/\eta_*$ and $1/\eta_*<(41/8)q^2$. The stated proof bounds a specific constant. [Shmalo, Theorem 1 and §4.1](https://doi.org/10.5281/zenodo.24738727)

For any $Y$, apply the Ruzsa triangle inequality twice. First $d(X,X)\le2d(X,Y)$. Then $d(Y,U_H)\le d(X,Y)+d(X,U_H)$. Adding gives a two-law subgroup constant $C_*\le 4C_d+1$. Since $\eta C_*<1$ implies all penalized minimizers have zero distance, the preprint implies
$$\eta_0(G)\ \ge\ \frac1{4/\eta_*+5}\ >\ \frac1{20.5q^2+5}.$$
This deduction is conditional on the preprint. The earlier cubic dependence follows from Gowers, Green, Manners and Tao. [Two-law conversion](../referenced-minima/README.md) · [GGMT, Theorem 1.3](https://arxiv.org/html/2404.02244v2)

For the tree cost $\Lambda$ of the construction, $A_q\eta_*+B_q\eta_*^2=1$, where
$$A_q=3q(q-1)+q+\frac{q^2\Lambda}{2(q-1)},\qquad B_q=\tfrac34q^2+\frac{q^3\Lambda}{4(q-1)}.$$
At $q=3$, $\Lambda=1$ gives $A_q=93/4$, $B_q=81/8$, $C_d=24.677619$ and a threshold lower bound of about 0.01003. At $q=5,7$, the constructed trees give $1/\eta_*\approx81.3358,170.7187$. The universal tree-cost estimate gives 95.6594 and 207.9140. The positive linear term $q$ alone forces $1/\eta_*>q$ in this calculation. Improving only the tree cost therefore cannot achieve a logarithmic coefficient with this endgame. [Tree costs and coefficients](coefficients.py)

## Which ratios can grow?

For iid copies of a law $U$, write $D_q=H(U_1+\cdots+U_q)-H(U)$, $W=\sum_{v=1}^{q-1}vU_v$, $L=H(W)-H(U)$, $d=d(U,U)$ and $\sigma=H(U_1+U_2)-H(U)$. The archived ratios $R_b,R_c,R_{33},R_{\rm comb},R_{bd}$ are respectively $D_q/\sigma,L/d,d/D_q,L/D_q,D_q/d$. Ratios at zero denominators have no interpretation.

* On $\mathbb Z/q$ take $U=(1-\epsilon)\delta_0+\epsilon\delta_1$. For fixed odd $q$, the entropy of a sum with $j$ nonzero one-event summands is $j\epsilon\log(1/\epsilon)+O_q(\epsilon)$, by conditioning on zero, one and multiple events. Consequently $R_b,R_{bd}\to q-1$, $R_c\to q-2$ and $R_{\rm comb}\to(q-2)/(q-1)$. These examples make two individual losses linear in $q$.
* Across the tested families and local optimization on cyclic groups of orders 3, 5, 7, 9, 11 and 13, the best observed $R_{\rm comb}$ was approximately 1.00, 1.30, 1.54, 1.68, 1.79 and 1.88. At $q=13$ the single ratio $R_c$ reached 11.94027. Four matched pairs of archived CPU and model-assisted searches agreed in their best scores. A fifth planned pair has only a CPU result in the archive.
* The conditional array calculation reconstructs eleven local candidates on small groups. In three nearly degenerate cases at $q=5,7,9$ the ratio $D_q/\sigma$ for the law conditioned on the two array sums was close to 1. These candidates have no global minimality certificate. A second scan on the prime cycles 7, 11 and 13 compares $D_q/d$ with the best subgroup distance divided by $d$. [Ratios and array inputs](endgame.json.gz) · [Conditional computation](conditional.py)

For a growing odd **prime** $q$ and fixed $c>0$, the same two-point law with $\epsilon=c/q$ gives a logarithmic example. The combined ratio at $q=397,c=1$ is 3.4314226. Its value divided by $\log q$ at this finite point is about 0.573. For the asymptotic coefficient one can compute the weighted-sum law explicitly. Every nontrivial Fourier coefficient equals
$$\prod_{v=1}^{q-1}(1-\epsilon+\epsilon e^{2\pi i v/q})=(1-\epsilon)^q+\epsilon^q.$$
Multiplication by any nonzero residue permutes the factors. Fourier inversion therefore gives equal mass to each nonzero residue, with total mass $(1-1/q)[1-(1-\epsilon)^q-\epsilon^q]\to 1-e^{-c}$. Thus $H(W)/\log q\to1-e^{-c}$. The unweighted sum has the binomial law modulo $q$, folding its last atom into zero. Its entropy converges to $H(\operatorname{Poisson}(c))$ by dominated convergence. Each binomial mass is bounded by $c^j/j!$, which gives a summable entropy tail using $-u\log u\le2\sqrt u$. Since $H(U)\to0$, the limit of $R_{\rm comb}/\log q$ is $(1-e^{-c})/H(\operatorname{Poisson}(c))$. This gives a lower-growth example. A matching upper bound over all laws is open here. The Fourier calculation completes the research sketch for this family and was added at publication, with no separate research review. [Closed-form and binomial check](sparse_prime.py)

## Reproduction and review

Grade C. Separate Claude calculations checked the main threshold witnesses, sparse ratios and the conversion of constants. The archived data include all 116 family winners recovered from the per-seed results, including the $\mathbb F_7^3$ witness unavailable to the original independent check. The release replay checks 149 quadruples, 369 single-law rows, eleven conditional arrays and eighteen coefficient rows. A second implementation checks 21 threshold witnesses by real-space convolution and independent subgroup enumeration. No ChatGPT research review or Lean formalization of these results is recorded.

Use Python 3.10+ with NumPy and SciPy. Run in this directory. The grid programs write to the specified output paths.

```sh
python replay.py
python direct_thresholds.py
python geometry.py
python sparse_prime.py
python family_grid.py family-grid.json
python subgroup_ratios.py subgroup-ratios.json
python search_families.py example.json 1 7x7:2:1:g2b
python search_tied.py tied-example.json 1 7x7:2:1
```

The order of a Latin square supporting a nonconstant scalar cancellation at prime modulus $p$ must be divisible by $p$. Growing-rank product laws also disprove a proposed shortcut from large entropy growth to bounded subgroup distance. [Divisibility proof, product examples and corrected bounds](../latin-square-endgame/README.md)
