# Supports and descent for an entropic Ruzsa functional

Let $X_1,X_2$ be independent on a finite abelian group, with laws $\mu_i$. For independent arguments write $d(X,Y)=H(X-Y)-(H(X)+H(Y))/2$. Put $k=d(X_1,X_2)$, $\bar H=(H(X_1)+H(X_2))/2$, and $\tau=k+\eta\sum_i d(X_i,\nu_i)$ for arbitrary fixed reference laws $\nu_i$. All entropies use natural logarithms.

For $G=\mathbb F_2$ and $0<\eta<1/4$, every global minimizer of $\tau$ has $k=0$. In any finite abelian group, there is also a dimension-free range in which the two **supports** of a minimizer are cosets of the same subgroup. At $\eta=1/9$ this range includes $k<\tfrac12\log(81/65)$. The masses inside those cosets can still require a separate comparison.

## One bit

Set $L=\log 2$, $M=L-\bar H$, $a=|1-2p_1|$, $b=|1-2p_2|$ for Bernoulli parameters $p_i$. Write $c_m=1/(2m(2m-1))$, $w_m=(a^{2m}+b^{2m})/2$. The binary entropy deficiency at bias $a$ has expansion $\sum_{m\ge1}c_ma^{2m}$. Hence $M=\sum c_mw_m$, $\bar H=\sum c_m(1-w_m)$, and the product bias of the difference gives
$$k=\sum c_m(w_m-a^{2m}b^{2m})\ge\sum c_mw_m(1-w_m).$$
If $w_1\le3/4$, this is at least $M/4$. Otherwise set $\epsilon=1-w_1$. The endpoint $\epsilon=0$ is immediate. For $0<\epsilon<1/4$, the $m=1$ term in $\sum c_m(w_m-1/4)(1-w_m)$ is at least $\epsilon/4$. Negative terms require $w_m<1/4$. By convexity $w_m\ge(1-\epsilon)^m$, so those terms have $m>t=3\log(4)/(4\epsilon)$. Their total absolute contribution is at most $1/(16\lfloor t\rfloor)$ by $c_m\le1/(4m(m-1))$ for $m>1$. Since $\lfloor t\rfloor\ge t-1>1/(4\epsilon)$, the positive term wins. Thus
$$k\ge\tfrac14\min(\bar H,L-\bar H).$$
Comparison with two point masses changes $\tau$ by at most $-k+\eta\bar H$. Comparison with two uniform laws changes it by at most $-k+\eta M$. These follow from $d(X,Y)\ge|H(X)-H(Y)|/2$. The better choice decreases $\tau$ by at least $(1-4\eta)k$. For coordinate-product laws, the same construction selects a coordinate subgroup with $\sum_i d(X_i,U_K)\le4k$ by additivity.

A second bound is $k\ge(1-2M)M$, since $\sum c_m a^{2m}b^{2m}\le w_1 M$ and $w_1\le2M$. At $\eta=1/9$, the global necessary inequality $k\le\eta\bar H$, together with the two unilateral uniform comparisons, already forces $k=0$ in one bit. Indeed, either $\bar H=0$ or $\bar H>L/2$ and $M\le4L/13$. The unilateral comparisons give $k\le(5/9)M$, whereas $1-8L/13>5/9$. See also the positive-distance [coordinatewise minimum](../collision-and-score/fixed-point-checks/README.md).

## A support gap

Take $0<\eta<1$, $\theta=(1+\eta)/2$, $A=\operatorname{supp}\mu_1$, $B=\operatorname{supp}\mu_2$ and $D=A-B$. Only local optimality against adding a small point mass in either coordinate is needed here. For $x\notin A$, replace $\mu_1$ by $(1-\epsilon)\mu_1+\epsilon\delta_x$. With $g(x)=\Pr(x-X_2\in D)$, the coefficient of $\epsilon\log(1/\epsilon)$ in the change of $\tau$ is $1-g(x)+\eta f_0(x)-(1+\eta)/2$, where $f_0$ is the mass outside the old reference-difference support after the replacement by $\delta_x$. Each entropy has this leading term because its old positive entries vary by $O(\epsilon)$ and its new entries have size $\epsilon q_j$. Local optimality and $f_0\le1$ imply $g(x)\le\theta$. Symmetrically $\Pr(X_1-y\in D)\le\theta$ for $y\notin B$.

Consequently $A=\{x:x-B\subset D\}$ and $B=\{y:A-y\subset D\}$. Their stabilizers equal $\operatorname{Stab}(D)=K$ by translation of these descriptions. A shift $t$ with $\Pr(X_2+t\in B)>\theta$ has $g(a-t)>\theta$ for every $a\in A$, hence $A-t=A$ and $t\in K$. The same dichotomy holds for $A$.

Write $\pi:G\to G/K$ and let $q_i$ be the laws on the quotient. If $q_2(c)>\theta$, then every $x$ with $\pi x\in\pi D+c$ satisfies $g(x)>\theta$. Thus $\pi A=\pi D+c$. For any $c'\in\pi B$, $\pi A-c'\subset\pi D=\pi A-c$ with equal cardinalities. The stabilizer of $\pi A$ is trivial, so $c'=c$. Therefore $B$ is one coset. The symmetric statement holds for $A$.

Set $Z=X_1-X_2$ and let $X_2'$ be an independent copy. Conditional on $X_2=b$, the distribution of $Z$ is supported in $A-b$. Relative entropy against the unconditioned law of $Z$ is at least $-\log\Pr(Z\in A-b)$ by the log-sum inequality. The latter event has probability $\Pr(X_1-X_2'+b\in A)$, at most $q_2(\pi b)+\theta(1-q_2(\pi b))$ by the shift dichotomy. Average over $b$, interchange the two sides and use $2k=I(X_1;Z)+I(X_2;Z)$. This proves
$$2k\ge\sum_{i=1}^2\mathbb E[-\log(\theta+(1-\theta)q_i(\pi X_i))].$$
Each side whose support contains more than one $K$-coset contributes at least $-\log(1-(1-\eta)^2/4)$. Proving that *all* global minimizers have single-coset supports from quotient constraints remains open in this approach.

## Quotients and a conditional induction

For any subgroup $K$, let $J_i=H(X_i+U_K)-H(X_i)$ with independent uniform noise. Smoothing both laws at once gives $k-d(\pi X_1,\pi X_2)\le\eta(J_1+J_2)/2$ at a global minimum. The smoothed distance equals the quotient distance. Each reference penalty increases by at most $J_i/2$ by data processing. Alternatively, compare with the two independently conditioned fibers of $\pi$ and average. The chain rule for the distance gives
$$d(\pi X_1,\pi X_2)+I(Z;\pi X_1,\pi X_2\mid\pi Z)\le\tfrac{\eta}{2}\sum_i H(\pi X_i).$$
Indeed the reference cost increases on average by at most half the projected entropy. For a binary character this and the one-bit bound force its mean entropy to be zero or at least $L/(1+4\eta)$ when $\eta<1/4$.

On $\mathbb F_2^n$, write $J_a(\mu)=H(\mu*U_{\{0,a\}})-H(\mu)$ for $a\ne0$, $j=(J_a(\mu_1)+J_a(\mu_2))/2$ and $z=J_a(\mathcal L(Z))$. Suppose that every pair in every dimension satisfies at least one of $\bar H\le Ck$ or $j\le C(j-z)$ in some nonzero direction. This unproved **directional inequality** implies $\sum_i d(X_i,U_K)\le Ck$ for some $K$. In the first case take $K=0$. In the second, quotient by $\{0,a\}$, apply induction and lift the subgroup. The loss in $k$ is exactly $j-z$, and lifting costs $j$. Dimension zero is immediate. The Ruzsa triangle inequality then gives strict descent of $\tau$ for $k>0$ and $\eta<1/C$. This argument requires an order-two subgroup at each quotient step. The converse implication from entropic PFR is unknown. Even in dimension one, the input $p_1=p_2=11/100$ requires $C>2.34117$. [Interval check](../finite-group-thresholds/binomial_certificate.py)

First-order stationarity alone gives a weaker conclusion. At $\eta=0$ a symmetric Bernoulli stationary law of bias $c\in(0,1)$ solves $\operatorname{atanh}c=2c\operatorname{atanh}(c^2)$, with $p=(1-c)/2\simeq0.12109$. Its distance is about 0.1486 and its log ratio under the nontrivial shift takes values about $\pm1.982$. The stationary KL identity therefore permits a nonconstant shift score. The separate entropy examples involving Gaussian digits do not test the additional stopping-pair hypothesis. [Earlier experiment and its conditioning assumptions](../collision-and-score/fixed-point-checks/README.md)

## Data, review and prior work

[Binary and quotient checks](bernoulli_checks.py), [support and mutual-information checks](support_checks.py) and [directional search](direction_search.py) run under Python 3 with NumPy and SciPy. The last script finds 0.427076 and 0.427942 in ranks two and three for the minimum searched ratio. The search gives no dimension-independent bound. [62 direction records](direction-rows.json) · [544 support and comparison records](support-rows.json)

Grade C exploratory note. The finite-group derivations received a separate Claude Opus review and code checks. The authorship and reviews share the Claude model family. No ChatGPT referee report, Lean formalization or external peer review is recorded for these lemmas. Gowers, Green, Manners and Tao proved the characteristic-two theorem for arbitrary rank at $\eta=1/9$. Their bounded-torsion extension uses a multidistance. Related entropic estimates and refinements are due to Green–Manners–Tao and Liao. [Characteristic two](https://arxiv.org/abs/2311.05762) · [Bounded torsion](https://arxiv.org/abs/2404.02244) · [Sumsets and entropy revisited](https://arxiv.org/abs/2306.13403) · [Liao](https://arxiv.org/abs/2404.09639)

[Integer support enumeration](support_enumeration.py) checks 694,323 ordered pairs on eight finite groups. Of these, 25,478 pass the support perturbation condition at $\eta=1/9$. It checks all nonempty uniform support pairs at orders up to eight. At order nine it samples the second support, and at every order it also samples integer-weighted laws. Group membership, stabilizers and the shift inequalities use integer comparisons. Entropy values are numerical.
