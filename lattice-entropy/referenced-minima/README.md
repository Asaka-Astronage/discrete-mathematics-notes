# Reference laws change the minimizers of entropic Ruzsa distance

With both reference laws uniform on an interval, a Gaussian pair cannot minimize the penalized functional on the real line at any positive penalty. On finite abelian groups, the corresponding subgroup-minimizer statement is quantitatively equivalent to an entropic Freiman–Ruzsa bound. These two conclusions concern different domains.

## First variation on the real line

For independent draws from densities $p,q$, set $d(p,q)=h(X-Y)-[h(X)+h(Y)]/2$ with natural logarithms. Take both references equal to $U$, uniform on $[0,1]$, and write
$$T_\eta(p,q)=d(p,q)+\eta\big(d(U,p)+d(U,q)\big).$$
The one-dimensional entropy power inequality gives $d(p,q)\ge(\log 2)/2$, with equality for Gaussians of equal variance. Translation is immaterial. Among Gaussian pairs, a best pair consists of two copies of a Gaussian $g_s$ whose scale minimizes $d(U,g_s)$. Such a scale exists. The function is continuous for $s>0$ by Gaussian domination locally in $s$, and $h(U-G_s)\ge\max(h(U),h(G_s))$ forces $d(U,g_s)\to\infty$ at both ends.

At any equal-scale Gaussian pair, varying one density to $g_s(1+\epsilon\phi)$ gives zero first variation of $d(p,q)$, since it is already at its differentiable minimum. Here $\phi$ can be bounded, compactly supported and have $\int\phi g_s=0$. Write $q_s$ for the density of $U-G_s$. The first variation of the reference term is $\int\phi(x)g_s(x)\psi_s(x)\,dx$, where
$$\psi_s(x)=-\int_0^1\log q_s(u-x)\,du+\tfrac12\log g_s(x).$$
The formula follows by differentiating the entropy integrals. The perturbation is bounded relative to the original density, as is its convolution relative to the unperturbed convolution, and the Gaussian tails integrate the logarithms.

For a centered Gaussian, $\log q_s(u-x)=-x^2/(2s^2)+O_s(1+|x|)$ uniformly for $u\in[0,1]$, by bounding its defining Gaussian average between the extrema on an interval of length one. Consequently $\psi_s(x)=x^2/(4s^2)+O_s(1+|x|)$, so it is nonconstant. Take two bounded intervals with different averages of $\psi_s$, use their normalized indicators to form a mean-zero $\phi$, and choose the sign giving negative first variation. For small $\epsilon$ this is a probability density and decreases $T_\eta$ whenever $\eta>0$. This rules out every Gaussian global minimizer for these references. It leaves open the form and existence of a global minimizing pair among general densities.

The tail argument was supplied in preparing this note to complete the nonstationarity check without relying on rounded grid values. It has no separate research review. The argument is specific to the stated uniform references.

## Numerical check

On grids of mesh 0.004 and 0.002 the optimal Gaussian scale was about 0.28097. At mesh 0.002 and $\eta=1/9$, a normalized fourth Hermite perturbation with coefficient about −0.00503 lowered the objective by $9.996\times10^{-6}$ relative to the best Gaussian pair on the grid. A sixth Hermite perturbation gave a decrease of $9.51\times10^{-8}$. The numerical densities are clipped at zero and renormalized. These checks do not estimate the distance to a global minimizer. An independent finite grid at scales 0.1, 0.3 and 1 gave positive first variations of the reference distance along its unnormalized fourth Hermite direction. [Full convolution](uniform_reference.py) · [Independent finite differences](variation_check.py)

If a minimizing pair $(p_\eta,q_\eta)$ exists, comparison with $(g_s,g_s)$ and nonnegativity of the reference distances give $0\le d(p_\eta,q_\eta)-(\log 2)/2\le 2\eta d(U,g_s)$. Thus as $\eta\downarrow0$ these pairs approach equality in the entropy power inequality. The qualitative stability theorem of El Fartass, Gavalakis and Kontoyiannis then gives $L^1$ approximation by Gaussian laws. This comparison supplies no rate of $L^1$ convergence or limiting Gaussian scale. The discrete stability problem motivating the comparison is described by Raghavan. [Entropy power stability](https://arxiv.org/abs/2611.27790) · [Discrete formulation](https://arxiv.org/abs/2512.11217)

## The two-law constant on a finite abelian group

Let $C_*(G)$ be the least $C$ for which $\min_H[d(X,U_H)+d(Y,U_H)]\le C\,d(X,Y)$ for all laws $X,Y$. In this section $d$ uses discrete entropy and $H$ ranges over subgroups. Write $P(\eta)$ for the assertion that every minimizer of $d(X,Y)+\eta[d(a,X)+d(b,Y)]$ has $d(X,Y)=0$, for every choice of references $a,b$.

1. If $\eta C_*<1$, choose $H$ for a candidate pair with $k=d(X,Y)>0$. By the Ruzsa triangle inequality, replacing both competitors by $U_H$ raises the sum of reference distances by at most $C_* k$. It removes $k$, hence strictly improves the objective. This proves $P(\eta)$.
2. If $P(\eta)$ holds, use $X,Y$ as their own references. Compactness gives a minimizer, which is a pair of uniform laws on translates of a common subgroup. Testing the original pair costs at most $(1+4\eta)d(X,Y)$ because $d(X,X),d(Y,Y)\le2d(X,Y)$. Translation invariance therefore yields $C_*\le1/\eta+4$.

For the threshold convention in the earlier note this gives $\eta_0\ge1/C_*$, and $\eta_0\le1/(C_*-4)$ **when $C_*>4$**. These implications avoid any assertion at an endpoint tie. In particular a rank-uniform lower bound of order $1/\log m$ at exponent $m$ is equivalent, up to absolute constants, to an entropic constant of order $\log m$. [Threshold definition and the zero-distance characterization](../finite-group-thresholds/README.md)

Gowers, Green, Manners and Tao's bounded-torsion Theorem 1.3 bounds each subgroup distance by $O(m^3)d(X,Y)$. The first implication above already gives the two-law assertion for $\eta=c/m^3$ with a sufficiently small absolute $c$. A separate preprint of Shmalo reports quadratic bounds for bounded-torsion subgroup approximation, including an explicit sum-doubling constant. Its named numerical constant belongs to its own normalization. That preprint has not been independently checked here. [GGMT, Theorem 1.3](https://arxiv.org/html/2404.02244v2) · [Shmalo preprint](https://doi.org/10.5281/zenodo.24738727)

For $d(X,Y)\le\varepsilon_0$, the small-distance proposition of Green, Manners and Tao gives a common subgroup with the sum of the two distances at most $24d(X,Y)$. For greater distances, testing just the point subgroup and $G$ gives a minimum at most $(\log|G|)/2$. Thus $C_*\le\max(24,\log|G|/(2\varepsilon_0))$. If $G$ is generated by $r$ elements and has exponent $m$, then $|G|\le m^r$. This proves the logarithmic bound at fixed rank. Removing the rank dependence remains open here. In the opposite direction, a uniform interval of length $\lfloor\sqrt p\rfloor$ on a prime cycle has self-distance below $\log2$ and sum of reference distances to the best subgroup equal to $\tfrac12\log p+O(1)$. [Small-distance proposition](https://arxiv.org/abs/2306.13403) · [Interval calculation](../odd-order-search/README.md)

Grade C working note. A separate Claude/Opus audit checked both finite-group implications and compared the Gaussian perturbations on two meshes. A separate implementation checked the sign of the real reference variation. The continuous lower bound is $(\log 2)/2$. The discrete lower bound is zero. No ChatGPT research review or Lean formalization of these deductions is recorded. Run the checks with Python 3 and NumPy.

```sh
python uniform_reference.py 0.004
python uniform_reference.py 0.002
python variation_check.py
```

For odd prime powers, the explicit one-law constant in Shmalo’s Theorem 1 yields a two-law threshold greater than $1/(20.5q^2+5)$, conditional on that theorem. [Prime-power calculations](../prime-power-search/README.md)
