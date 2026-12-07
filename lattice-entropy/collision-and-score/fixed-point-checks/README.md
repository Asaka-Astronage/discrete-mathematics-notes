# A coordinatewise minimum with positive distance on the Boolean group

At the weight $\eta=1/9$ used by Gowers, Green, Manners and Tao, the Shannon objective already has a full-support saddle on $\mathbb F_2$. Keeping either marginal fixed, the other marginal is a global minimizer. Changing both marginals to point masses lowers the objective from $0.18676235$ to $0.01089323$. Thus a fixed-point or one-marginal test cannot replace the joint comparisons in GGMT’s Proposition 2.1. That proposition concerns a **joint global minimum**. [GGMT, §§2 and 7](https://arxiv.org/html/2311.05762v2) · [Earlier one-marginal identity](../README.md)

## The witness and a one-variable proof

Let $h(x)=-x\log x-(1-x)\log(1-x)$, $x\star y=x+y-2xy$ and $d(x,y)=h(x\star y)-(h(x)+h(y))/2$. These are Bernoulli laws on $\mathbb F_2$, with natural logarithms and $0\log0=0$. For both references take $r=1/50$ and write
$$
\tau(x,y)=d(x,y)+\eta[d(x,r)+d(y,r)],\qquad c=(1+\eta)/2 .
$$
On the diagonal, the first partial derivative is
$$
g(p)=(1-2p)h'(p\star p)+\eta(1-2r)h'(p\star r)-ch'(p).
$$
It has opposite signs at the two endpoints of $(0.13991960152674198,\ 0.13991960152674199)$, positive at the left endpoint. Continuity gives a root $p$ there. Both partial derivatives vanish by symmetry. At every point of this interval the diagonal Hessian entry lies between 0.9939 and 0.9941. The eigenvalue in the $(1,1)$ direction is between $-4.142$ and $-4.141$, and the one in the $(1,-1)$ direction lies between $6.129$ and $6.130$. In particular $g'$ is negative throughout the interval. The checker encloses the derivatives using outward interval arithmetic. [Interval checker](bernoulli_saddle.py)

For the global one-coordinate assertion, fix $y=p$, put $u=x(1-x)$, $a_t=(1-2t)^2$ and $b_t=t(1-t)$. With $F(x)=\tau(x,p)$,
$$
uF''(x)=c-\frac{a_pu}{b_p+a_pu}-\eta\frac{a_ru}{b_r+a_ru}.
$$
The right side is strictly decreasing in $u$. On $(0,1/2)$, $u$ increases and $F''$ can change sign at most once, from positive to negative. Here $F'(0+)=-\infty$, $F'(p)=0$, $F''(p)>0$ and $F'(1/2)=0$. Thus $F$ decreases up to $p$ and increases from $p$ to $1/2$. Reflection $F(1-x)=F(x)$ gives the two global minimizers $p,1-p$ of this slice. Interchanging the marginals gives the other slice. This argument uses the interval bounds for this particular reference and weight.

| Pair of marginals | Objective $\tau$ (nats) |
|---|---:|
| $(p,p)$ | 0.18676235 |
| $(0,p)$ | 0.227712 |
| $(1/2,p)$ | 0.197083 |
| $(0,0)$ | 0.01089323 |
| $(1/2,1/2)$ | 0.06612312 |

At the saddle $d(p,p)=0.14704981$. A direct computation of the two-element difference laws and a grid with one marginal fixed give the same objective. An earlier successive best-response calculation drifted to the boundary $0.3$ of its search interval. The curvature at that endpoint concerns a different point. The derivative bracket above locates the saddle itself. Numerical searches over other references use a finite grid for the one-coordinate minimum. Only the specified witness has the slice proof above. [Direct comparisons and reference grid](joint_comparisons.py) · [Numerical stationary-point search](bernoulli_search.py)

The larger numerical search used $25\times25$ ordered reference pairs, with 36 initial guesses per reference pair. It kept positive-distance stationary candidates passing both one-coordinate grids and then tested the additional necessary entropy bound $k\le\eta[h(p_1)+h(p_2)]/2$. At weights $1/9,0.3,0.5,0.7,0.9,0.99$ the candidate counts were respectively 2492, 2469, 2388, 1986, 1352, 876. Of these, 0, 12, 788, 1708, 1352, 876 passed the additional bound. Curvature was classified on a separate, smaller reference grid: all 144 candidates found there at $1/9$ had numerical saddle signatures. These counts depend on finite-difference tolerances, initial guesses and rounding. Completeness of the stationary-point search is open. [Reference grid](joint_comparisons.py) · [Curvature grid](bernoulli_search.py)

## Embedded integer Gaussians and conditioning

Let $U$ be a centered discrete Gaussian truncated to $[-R,R]$ with weights proportional to $\exp(-j^2/(2\sigma^2))$. Encode $d$ independent copies as $X=\sum_{i=0}^{d-1}L^iU_i$, and take an independent copy $X'$. Measure $k=H(X-X')-H(X)$ and $\delta=I(X+X':X-X'\mid (X+X')\bmod2)$. For $d>1$ the listed odd bases satisfy $L>4R$, so the digit representations of sums and differences are injective. Since $(X+X',X-X')$ determines $(X,X')$ over the integers, symmetry gives the exact identity
$$\delta=2k-H((X+X')\bmod2).$$
The parity is a function of both outputs. Also $k=d[H(U-U')-H(U)]$, and the bias of the parity of $X+X'$ is $(\mathbb E(-1)^U)^{2d}$.

| $d$ | $\sigma$ | $R$ | $L$ | $k$ (nats) | $\delta$ (nats) |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 15 | 1 | 0.346573799 | 0.000000418 |
| 2 | 2.5 | 10 | 61 | 0.693193244 | 0.693239307 |
| 3 | 2 | 8 | 41 | 1.039772328 | 1.386397475 |

The parity entropy is approximately $\log 2$ in all three cases. At dimensions two and three the discrepancies from $(d-1)\log2$ are about $0.000092$ and $0.000103$ nats. Truncation matters even at dimension one. The measurements concern the displayed iid pair. The proposed stopping bound also conditions on a further sum and assumes a stopping pair. Both hypotheses still require separate checks before these examples could be used against that bound. [Digit and direct-convolution calculations](embedded_gaussians.py)

## Further finite checks

* For the signed matrix $M$ with rows $(0,1,1,1),(1,0,1,-1),(1,-1,0,1),(1,1,-1,0)$ set $Y=MX$ and $S=\sum_i X_i$. Column sums give $\sum_iY_i=S+2X_1$. The weighted identity $3Y_1+Y_2+Y_3+Y_4=3S$ holds in every abelian group. For independent standard Gaussian inputs the conditional covariance is $3I-ww^T/4$, $w=(3,1,1,1)^T$. Its off-diagonal entries show why orthogonality alone cannot imply conditional independence given $S$. The script also calculates $I(X_1:X_2\mid S)=2H_3-H_2-H_4$ for four independent draws from each sampled Boolean set, where $H_j$ is the entropy of the sum of $j$ draws. These finite examples measure small conditional information. [Frame and finite-set checks](finite_examples.py)
* For uniforms on radius-one Hamming balls, the measured second eigenvalues of $f\mapsto\mathbb E[\mathbb E(f(X)\mid X-X')\mid X]$ in dimensions 4 through 8 are $0.3,1/3,5/14,3/8,7/18$. The one-sided point-mass comparison with the ball as reference fails in dimensions 5 through 8. The same script measures Bernoulli product controls and the spectrum for random finite laws. [Finite spectral checks](finite_examples.py)
* At $\eta=1/9$, the narrow cyclic Gaussian experiment on $\mathbb Z/64$ with $\sigma=3$ gives $k\approx0.346574$ and $H\approx2.5176$, violating the necessary test $k\le\eta H$. The $\sigma=8$ iteration reaches numerical uniformity. These are finite iterates. Six older narrow-width rows contained undefined masses after floating-point underflow. The reproduction averages log probabilities only over positive input weights and checks finiteness. [Narrow-width controls](wrapped_flow.py) · [Wide-width controls](finite_examples.py)

**Verification.** Grade C research correction. A Claude Opus review identified the Bernoulli saddle. A second implementation checked the values and the best-response grid. The publication check brackets the root, certifies the Hessian signs with intervals and supplies the one-variable global-minimum argument. The digit-factorized recalculation independently reproduced all three integer examples. Separate code enumerates integer differences in the two smaller cases. No ChatGPT review, Lean formalization or external review of these deductions is recorded. The simulations supply finite controls and leave the general PFR questions open.

Run from this directory with Python 3. The Gaussian digit check uses the standard library, the interval check uses mpmath, and the optional extended sweeps use NumPy and SciPy.

~~~sh
python3 bernoulli_saddle.py
python3 embedded_gaussians.py
python3 finite_examples.py
python3 wrapped_flow.py
python3 bernoulli_search.py
python3 joint_comparisons.py
~~~

The positive-distance saddle can also be compared with the [global one-bit descent bound and support theorem](../../support-and-descent/README.md). The finite-cycle extension has [explicit prime-cycle counterexamples](../../finite-group-thresholds/README.md).
