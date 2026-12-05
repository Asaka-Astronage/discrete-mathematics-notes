# What remains of the zero-sum identity over the integers

Fix $m\ge2$, and let $Y_{ij}$ be independent copies of the law $X_i$ in row $i$, indexed by $0\le i,j<m$. Let $r_{ij}$ be the representative of $-i-j$ modulo $m$ in $[0,m)$. Write $W=\sum Y_{ij}$, and let $Z_1,Z_2,Z_3$ be the sums with coefficients $i,j,r_{ij}$ respectively. In any abelian group

$$
Z_1+Z_2+Z_3=mC,\qquad C=\sum_{ij}\left\lceil\frac{i+j}{m}\right\rceil Y_{ij}.
$$

This follows coefficient by coefficient. For $m=2$, $C=W-Y_{00}$. In a group killed by $m$ this gives the zero triple in (5.14) of Gowers–Green–Manners–Tao. [GGMT, §5.2](https://arxiv.org/html/2404.02244v2)

## The entropy term and its proof

For any jointly distributed triple $T_1,T_2,T_3$, put $P=T_1+T_2$ and $\delta=\sum_{a<b} I(T_a:T_b)$. Expanding each mutual information gives

$$
3I(T_1:T_2)+2H(P)-H(T_1)-H(T_2)=\delta+D,
$$

where

$$
D=2(H(P)-H(T_3))+2H(T_3\mid T_1,T_2)-H(T_2\mid T_1,T_3)-H(T_1\mid T_2,T_3).
$$

The last three terms equal $H(T_1,T_3)+H(T_2,T_3)-2H(T_1,T_2)$. When the triple sums to zero, each pair determines the third and $H(P)=H(T_3)$.

For reference laws $A_1,\dots,A_l$ and $\alpha\ge0$, there is a law $U$ supported on the support of $T_2$ such that

$$
d[U;U]+\alpha\sum_j d[A_j;U]
\le 2(\delta+D)+\alpha\sum_j d[A_j;T_2]+\tfrac{\alpha l}{2}(I(T_1:T_2)+H(P)-H(T_1)).
$$

Take $U$ to be the law of $T_2$ on a sum fibre. By the Ruzsa triangle inequality the fibre self-distance is at most twice the distance between the two conditional laws. The entropic Balog–Szemerédi–Gowers inequality bounds the average of the latter by $\delta+D$. Conditioning each reference distance costs at most $I(T_2:P)/2$. Use $I(T_2:P)=I(T_1:T_2)+H(P)-H(T_1)$ and choose a fibre at most as large as the average. This extends the calculation in Lemma 5.5.

Now use $(T_1,T_2,T_3)=(Z_1,Z_2,Z_3)$ conditional on $W=w$ and average. Denote the resulting $D,\delta$ by $D_*,\delta_*$. Permuting $j\mapsto r_{ij}$ preserves the law in every row, hence $(W,Z_1,Z_2)$ and $(W,Z_1,Z_3)$ are equidistributed. The joint-entropy correction in $D_*$ therefore reduces to $H(Z_2,Z_3\mid W)-H(Z_1,Z_2\mid W)$. With iid cells, transposition makes this vanish and

$$
D_*=2\bigl(H(Z_1+Z_2\mid W)-H(Z_3\mid W)\bigr).
$$

Over the integers the residues of $Z_1+Z_2$ and $Z_3$ modulo $m$ determine each other. The entropy difference therefore depends on the quotient digits conditional on the common residue and on $W$.

For the conditional stopping application let $k=H(\sum_i X_i)-m^{-1}\sum_i H(X_i)$ for independent draws. Assume GGMT (5.1)–(5.2) for all the competitors used (in particular one may assume (5.2) for every tuple), and $0<\eta<1$. Set $e_*=H(Z_1+Z_2\mid W)-H(Z_1\mid W)$. The preceding inequality with $\alpha=\eta/m$ gives

$$
(1-\eta)k\le m(2+\eta/2)\delta_*+2mD_*+(\eta m/2)e_*+15\eta m^2\log_2(m)k,
\qquad \delta_*\le6m(2m+1)\eta k .
$$

Indeed (5.23)–(5.24) compare the repeated law on each fibre to $k$. The reference increments cancel with $m\alpha=\eta$. Bound the remaining term $\eta\sum_i d[X_i;Z_2\mid W]$ by Lemma 5.4(iv) and the three conditional mutual informations by Proposition 5.3. With iid cells, $e_*=D_*/2$. In the original proof the factor of order $m^3$ comes from the repeated-law distance bound, the $m$ columns and the sum of the $m$ self-distances. [GGMT, §§3–5](https://arxiv.org/abs/2404.02244)

## Measurements and corrections

| Input | Calculation | Result |
|---|---|---|
| One-dimensional iid continuous Gaussians of variance $v$ | Conditional covariance of $(Z_1,Z_2,Z_3)$ given $W$ | Equal conditional variances $v m^2(m^2-1)/12$ and zero pairwise covariances. Thus $\delta_*=0$ and $D_*=\log2$ at every $m$. |
| Truncated lattice Gaussians | Eight widths and $m=2,3,5,8$, two radii | At width 2, $m=2$, $D_*$ agrees with $\log2$ to numerical precision. All 32 inputs violate the point-mass condition $\sum H(X_i)\ge2(1-\eta)k/\eta$ at the listed $\eta$. |
| Uniform on 2, 4 or 8 consecutive integers, $m=2$ | All have exactly uniform parity | $D_*$ is approximately 0.519860, 0.656687 and 0.675264 respectively. Parity alone does not determine the term. |
| $a+64b$, $a,b$ independent truncated Gaussians of width 1 | Same integer group, separated digits | $D_*/\log2$ is about 1.9997 for $m=2$ and 2.0000 for $m=3$. |

For the continuous row, project each coefficient array orthogonally off the constant array. The arrays of centred row, column and residue coefficients have zero pairwise inner products, since all rows and columns of the residue array permute $0,\ldots,m-1$. Their squared norms are $m^2(m^2-1)/12$.

Run `python carry_drift.py` for the 32 two-radius comparisons (NumPy), or add `--csv` to write the table to standard output. The FFT grid and the entropy cutoff make these finite numerical estimates. A direct-convolution implementation checks five parameter pairs at two radii (NumPy and SciPy). Direct enumeration at $m=3$ also tests the full non-iid identity. The binary-digit tower calculation uses a top modulus large enough to distinguish the support of the sum. [32-row table](carry-gaussians.csv) · [FFT computation](carry_drift.py) · [Convolution](carry_convolution.py) · [Non-iid identity](carry_identity.py) · [Parity examples](carry_parity.py) · [Binary-digit decomposition](check_m2.py) · [Other finite inputs and representatives](suite_extra.py)

Grade C working record. A separate Claude Opus review verified the algebra and required removal of the stopping interpretation of the Gaussian table. The author and reviewer models were from the same family. Separate implementations reproduced selected finite cases. These carry deductions have no post-completion ChatGPT review or Lean formalization. Gaussian stability for integer stopping tuples remains open here. Bloom's function-field theorem uses a finite-subgroup model and structure under multiplication by $t$. Small doubling alone need not control $A+tA$ in that setting. The Gaussian increment $\tfrac12\log 2$ per coordinate also differs from the increment for a long uniform integer interval (limit $1/2$ nat in one dimension). [Bloom](https://arxiv.org/abs/2501.11580) · [Tao, entropy sumset estimates](https://arxiv.org/abs/0906.4387) · [Raghavan](https://arxiv.org/abs/2512.11217)
