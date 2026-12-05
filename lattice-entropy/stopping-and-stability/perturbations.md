# Comparison laws and perturbations of the four-input distribution

## A two-input comparison

For independent integer variables $X,Z$ let $A=X+Z$, $B=X-Z$, $W=A\bmod2$, $\delta(X,Z)=I(A;B\mid W)$, and $d[X;Z]=H(B)-(H(X)+H(Z))/2$. The map $(X,Z)\mapsto(A,B)$ is injective and either coordinate determines $W$. Consequently
$$d[X;Z]+d[X;-Z]=I(A;B)=H(W)+\delta(X,Z).$$
The smaller distance is at most half the right-hand side. This permits a comparison family closed under reflection, including point masses, two-point laws and lattice Gaussians. A sufficient open estimate is $\inf_Z\delta(X,Z)\le C\delta(X,X)$ for small self-defect, with the infimum over this family and an independent copy in the self-defect.

Using the parity entropy of $X+X'$ in place of that of $X+Z$ introduces a first-order obstruction. Tilt a centered lattice Gaussian by $1+\epsilon(-1)^x$ and renormalize, with $\epsilon$ small enough to preserve log-concavity. The excess for a centered Gaussian comparator has a linear term, while the self-defect starts at quadratic order in the tilt. For width $\sigma$, the leading parity entropy gap of the unperturbed Gaussian has coefficient $8e^{-2\pi^2\sigma^2}$, and the linear coefficient in the excess has magnitude asymptotic to $4e^{-3\pi^2\sigma^2/2}$. Two high-precision examples give excess/self-defect ratios about 463 and $5.59\times10^5$ at widths 1.2 and 1.5. Controlling the infimum over all comparators and the remainder uniformly as the width varies remains open. For the large-variance log-concave context see [Gavalakis and Kontoyiannis](https://arxiv.org/abs/2509.14021).

At a continuous standard Gaussian take the quadratic coefficient $Q$ of the sum/difference mutual information, in the convention of twice the second-order entropy coefficient. Relative perturbations use orthonormal probabilists' Hermite polynomials $h_n$. Projection onto either normalized sum or difference scales the input mode by $2^{-n/2}$, with the sign of the difference mode changing for odd $n$. Orthogonality diagonalizes the entropy expansion:
$$Q(h_n,0)=1-2^{1-n},\qquad Q(h_n,h_n)=2-2^{2-n}(1+\mathbf1_{2\mid n}).$$
After removing normalization, translation and variance directions, the ratio $Q(u,0)/Q(u,u)$ lies between $1/2$ and $7/12$. It equals $1/2$ on odd modes and reaches its maximum at degree four. The finite lattice Hessian scan with fitted Gaussian tangents reaches about 0.6157. A width-uniform discrete upper bound requires a further argument.

## Four input variables

Use $P,Q,Z,S$ as in the [signed-coordinate definitions](../projection-theorem/stopping-conditions.md). Write $m=I(P;Q)$, $x=I(P;Z)$, $y=I(Q;Z)$, conditioning all three on the common parity when present. The interaction $\iota=m-J_3=x-J_2=y-J_1$ follows from the chain rule. A subscript denotes a Taylor coefficient in the perturbation parameter.

**Product base.** If $P,Q,Z$ are independent at the base density and $F$ is the first-order score, the quadratic coefficient of $I(P;V)$ is half the squared norm of the part of $\mathbb E[F\mid P,V]$ orthogonal to the two single-coordinate scores. Subtract the terms for $V=Q$ and $V=Z$ from the term for $V=(Q,Z)$. The pure three-coordinate component is all that remains, giving $\iota_2=-\|F_{PQZ}\|^2/2$.

**Uniform input on an odd cycle.** Take four iid inputs on $\mathbb Z/q$, $q$ odd, with density $1+\epsilon u$ relative to uniform measure, for a fixed real nonzero mean-zero $u$. Put $\widehat u(\xi)=q^{-1}\sum_j u(j)e^{-2\pi i j\xi/q}$ and $w(\xi)=|\widehat u(\xi)|^2$. Each nonconstant single-input character uses all four transformed coordinates because 4 is invertible. Its projection to any three vanishes. The second-order pair score for $P,Q$ is the sum of two autocorrelations at $(P+Q)/2$ and $(P-Q)/2$. Parseval and the independence of these two linear forms give
$$m_4=(J_i)_4=\sum_\xi w(\xi)^2$$
for all six entries, including the primed ones. Their ratio $m/\sum J$ tends to $1/6$. The three-coordinate interaction vanishes at orders four and five. At order six the product of the three pair scores contributes $4\sum w^3$. The squared norm of the third-order pure triple score contributes the second term below, by summing its zero-frequency triples:
$$\iota_6=4\sum_\xi w(\xi)^3-2\sum_{\xi+\eta+\theta=0}w(\xi)w(\eta)w(\theta).$$
For $u(j)=\cos(2\pi j/q)$ this gives $1/16$ at $q=3$ and $1/8$ for odd $q\ge5$. Different directions can change the sign. Aliasing on the even cycle of order four requires a separate computation.

**Equal Gaussian widths.** At an iid continuous Gaussian base the Hermite modes diagonalize the four-input quadratic forms. Orthogonal projection of each original standardized input axis onto a coordinate subspace gives the inner products of conditional Hermite scores by raising the projected correlations to power $n$ (Mehler's identity). Substitution in the six entropy differences gives zero for $m_2$ on odd modes and, for even $n\ge4$,
$$\frac{m_2}{(\sum J)_2}=\frac{2^{n-1}-2}{3[(3^n+7)/2-2^{n+1}]}.$$
The upper bound $1/6$ follows from $6\cdot2^n\le3^n+15$ and is attained at $n=4$. The denominator coefficient decays as $12(3/4)^n$ as $n\to\infty$. These are coefficient comparisons. The [exact rational check](hermite_modes.py) implements the projections directly.

**Different Gaussian widths.** Put $\rho=(\sigma_1^2-\sigma_2^2)/(\sigma_1^2+\sigma_2^2)$ and $r=\max(\sigma_i)/\min(\sigma_i)$. The base already has $\sum J=-\log(1-\rho^2)$. At that base $P$ is independent of $(Q,Z)$ and the Gaussian correlation between $Q$ and $Z$ is $\rho$. If $T$ is the quadratic coefficient of $I(P;Q,Z)$, maximal correlation gives $m_2+x_2\le(1+|\rho|)T$, while $(J_2)_2+(J_3)_2=2T-m_2-x_2$. Thus $m_2+x_2\le r^2[(J_2)_2+(J_3)_2]$. Finite mode calculations through degree 60 reach $(1+\rho^2)/(1-\rho^2)$, for example $337/288$ at $r=4/3$. The interaction can now be positive even at quadratic order.

A lattice parity tilt at amplitude 0.8 gives $m\approx0.357$ and $\sum J\approx0.196$. A rare-mixture example gives $\iota/\sqrt{mxy}\approx20.5$. The latter refutes a universal constant 4 under unrestricted rare mixtures. The cubic product estimate at a product base applies to the Taylor expansion and to leading terms when the pair scores have comparable orders. Unequal orders and nonlinear global stability remain open. These are statements about the indicated labels and perturbations.

Grade C. Two separate Claude models carried out the mathematical and numerical review of the two-input and four-input calculations. The parity constants, Hermite formulas, odd-cycle tests and width calculations have independent implementations. No completed ChatGPT review, Lean proof or external referee report covers these perturbation results. [Data and reproduction](README.md)
