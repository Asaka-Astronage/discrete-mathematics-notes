# Collision entropy, score updates and sum–difference conditioning

Two exact finite examples limit attempts to use collision entropy in the Shannon-entropy argument for polynomial Freiman–Ruzsa. Four sets of experiments also compare the effects of conditioning, changing the reference weight and passing to the Fourier transform. All logarithms below are natural. The reference for the Shannon distance, the variational objective and the entropic Balog–Szemerédi–Gowers inequality is Gowers, Green, Manners and Tao (GGMT). [GGMT, including Appendix A](https://arxiv.org/html/2311.05762v2)

## Two counterexamples with rational certificates

Write $C(p)=\sum_xp(x)^2$, $H_2(p)=-\log C(p)$, and let $p*\tilde q$ denote the difference law of independent draws. Define $d_2(p,q)=H_2(p*\tilde q)-(H_2(p)+H_2(q))/2$.

* On $\mathbb F_2^2$, in the order $00,01,10,11$, take $X=(1/2,1/2,0,0)$, $Y=(1/2,1/4,1/4,0)$ and $Z=(1/2,0,1/2,0)$. Direct convolution gives $C(Y)=3/8$, $C(X*\tilde Z)=1/4$ and $C(X*\tilde Y)=C(Y*\tilde Z)=5/16$. Thus the exponential of $d_2(X,Y)+d_2(Y,Z)-d_2(X,Z)$ is $24/25$. The collision analogue of the triangle inequality fails already on this four-element group.
* Let $p$ be uniform on two consecutive integers and put $\rho=p*\tilde p$. Consider $J=\|\rho*\rho\|_2^2\,\sum_x\rho(x)^4/(\sum_x\rho(x)^2)^4$. The masses of $\rho$ are $(1,2,1)/4$ and those of $\rho*\rho$ are $(1,4,6,4,1)/16$. Substitution gives $J=35/36$. The same value holds for a pair differing by an element of order at least five, since the five possible sums remain distinct. For differences of orders two, three and four the values are $1,43/36,1$.

Both calculations use exact fractions. The separate floating-point implementation uses Fourier convolution for $J$ and direct convolution for the triangle. [Exact checker](collision_certificate.py) · [Independent numerical checks](finite_checks.py) · [Energy experiments, 162 records](energy/observations.json)

**Conditioning with collision weights.** For a pair $(X,S)$ set $w_s=\Pr(S=s)^2/C(S)$. Squaring the joint mass and summing gives $C(X,S)=C(S)\sum_s w_s C(X\mid S=s)$. This is the chain rule for the corresponding conditional collision entropy. For independent inputs with $f_i=|\widehat p_i|^2$, $\rho_i=p_i*\tilde p_i$ and $e_{ij}=\sum_a\rho_i(a)\rho_j(a)$, Parseval gives $C(X_i+X_j)=C(X_i-X_j)=e_{ij}$. Splitting four independent inputs by the two sums $A=X_1+X_3$, $B=X_2+X_4$, with $D=A-B$, leads to the correction
$$
\widetilde H_2(X_1-X_2\mid D)-\widetilde H_2(X_1-X_2\mid A,B)
=\log\frac{(\int f_1 f_2 f_3 f_4)\sum_a \rho_1(a)\rho_2(a)\rho_3(a)\rho_4(a)}
                    {e_{12}e_{34}e_{13}e_{24}}.
$$
Here the Fourier integral is the normalized sum on the finite dual group, and each conditional entropy is $-\log\sum_s w_s C(X\mid S=s)$. The direct joint-law enumeration and the Fourier expression agree on the tested cyclic groups of orders five and seven. The correction can be negative for four different laws on $\mathbb F_2^2$. [Direct fibre enumeration](energy/e_tests3.py) · [Mixed pairings](energy/e_tests7.py)

## A conditional Shannon-distance inequality

Let $(A,B)$ have a joint law of finite support in an abelian group $G$. Put $P=A+B$, $Q=A-B$, $\pi=P\bmod 2G$, $t=H(A,B\mid P,Q)$ and $\delta=I(P:Q\mid\pi)$. Write $d$ for the analogous distance using Shannon entropy. Within each indicated fibre, the two conditional marginals in $d$ are sampled independently. Then

$$
\tfrac12\mathbb E_p d[A\mid P=p\,; B\mid P=p]
+\tfrac12\mathbb E_q d[A\mid Q=q\,; {-B}\mid Q=q]
\le 2I(A:B)+\delta+H(\pi)-t.
$$

Apply the conditional inequality of GGMT Lemma A.2 to $(A,B)$ and $(A,-B)$. Its sum-fibre argument uses the abelian identity $A_1-B_2=A_2-B_1$ for two pairs of the same sum. Adding the two inequalities bounds twice the left side by $6I(A:B)+2[H(P)+H(Q)-H(A)-H(B)]$. The class $\pi$ is a function of either $P$ or $Q$, so $I(P:Q)=H(\pi)+\delta$. Substituting $H(A,B)=H(P)+H(Q)-H(\pi)-\delta+t$ gives the displayed bound. The script compares both sides for 1,200 sampled joint laws. Subsequent reference-cost estimates needed for a PFR argument remain open. [GGMT Lemma A.2](https://arxiv.org/html/2311.05762v2#A1) · [Finite test](sum_difference/kb72.py)

For independent centered discrete Gaussians on the integers with the same variance parameter $\sigma^2$, the joint mass of $(P,Q)=(s,q)$ is proportional to $\exp(-(s^2+q^2)/(4\sigma^2))$ on pairs of equal parity. Conditional on that parity it factors, so $\delta=0$. The independent check on truncated Gaussians at $\sigma=1.5,3$ gives residuals of about $2.2\times10^{-16}$. Two independent uniforms on $\{0,\ldots,9\}$ give $\delta=0.289226802$. [Independent check](parity_check.py) · [Sum–difference experiments, 67 records](sum_difference/observations.json)

## Changing one marginal of the Shannon objective

On a finite group fix full-support laws $\mu_1,\mu_2,\nu_1,\nu_2$ and $\eta\ge0$. Consider $\tau=d(\mu_1,\mu_2)+\eta[d(\mu_1,\nu_1)+d(\mu_2,\nu_2)]$. Put $p=\mu_1*\tilde\mu_2$, $q=\mu_1*\tilde\nu_1$ and $c=(1+\eta)/2$. Define

$$
g(x)=\mathbb E_{Y\sim\mu_2}[-\log p(x-Y)]+\eta\mathbb E_{Z\sim\nu_1}[-\log q(x-Z)],
\qquad \mu_*(x)\propto\exp(-g(x)/c).
$$

For any replacement law $r$, the change in $\tau$ when only $\mu_1$ is replaced is

$$
c[D(r\Vert\mu_*)-D(\mu_1\Vert\mu_*)]
-D(r*\tilde\mu_2\Vert p)-\eta D(r*\tilde\nu_1\Vert q).
$$

Indeed, $H(v)-H(u)=-\sum(v-u)\log u-D(v\Vert u)$. Apply this to the two convolution terms and collect the input entropy with the linear term in $g$. Taking $r=\mu_*$ gives a nonincreasing one-marginal update. The experiment with 240 trials reports a maximum residual of $2.4\times10^{-15}$. The simultaneous updates and fixed points recorded in the tables are numerical observations. The numerical update permits mass at every point with finite potential. [Identity test](score/test2.py) · [Implementation](score/score_lib.py)

For $\mathbb F_2$, take both references to be $\mathrm{Bernoulli}(0.1)$ and set $\eta=2$. The symmetric pair with success probability $0.00431$ gives $\tau\approx0.6462621$, below the point-mass pair ($0.6501659$) and the uniform pair ($0.7361284$). Its Shannon distance is about $0.02161$. These are the only two types of zero-distance pairs on $\mathbb F_2$, up to translations. The trial is a feasible comparison and does not locate the exact minimizer or establish a universal weight threshold. GGMT uses $\eta=1/9$. A separate enumeration of uniform radius-one Hamming balls in dimensions 5, 6 and 7 gives self-distances $0.91551024$, $1.07379683$ and $1.21300757$. [Bernoulli and Hamming checks](finite_checks.py) · [Score experiments, 259 records](score/observations.json)

At the GGMT weight $\eta=1/9$, the Bernoulli objective has a full-support point that minimizes each coordinate separately and is a saddle for joint changes. Three integer examples also distinguish a parity-only test from the further conditioning required in the stopping argument. [Proof, corrections and independent checks](fixed-point-checks/README.md)

## Two continuous Fourier examples

For a density with characteristic function $\phi$ let $w=|\phi|^2$ and $D=-\int w\log w/\int w$. For a Gaussian, $D=1/2$ and $d_2(p,p)=\tfrac12\log2$. For a triangular density the corresponding pair is approximately $(0.47929,0.32983)$, and for a rescaled beta$(3,3)$ density it is $(0.46015,0.32437)$. The direct quadrature agrees with the finite Fourier calculation to the displayed precision. Both examples give smaller values than the Gaussian. The comparisons leave the global infima open. [Quadrature](quadrature.py) · [Fourier experiments, 102 records](fourier/observations.json)

On a finite abelian group let $\Phi(s)=\log\int w^s$. Convexity of $\Phi$ gives $-\Phi'(2)\le d_2(p,p)=\Phi(1)-\Phi(2)\le-\Phi'(1)=D(p)$. The left endpoint equals $D(p*\tilde p)/2$. Also $D(p)=0$ exactly when $w\in\{0,1\}$ at every character: the summands $-w\log w$ are nonnegative. Characters with $w=1$ are constant on the support of $p$ and form a subgroup. Fourier inversion and Parseval then give uniform mass on a coset of its annihilator. These identities explain what the finite Fourier measurements detect. [Finite Fourier calculations](fourier/t2_f2n.py)

## Reproduction and review

From this directory use Python 3, NumPy and SciPy. The exact certificate needs only the standard library. The following commands check the main examples. Scripts alongside each observations file implement the additional searches. For the score flow use either the argument `f2` or `z`. The randomized sum–difference programs take a seed (`kstar_search.py`) or the trial count and optional seed (`sc_f2.py`). Optimization and floating-point cutoffs affect the last digits.

~~~sh
python3 collision_certificate.py
python3 finite_checks.py
python3 parity_check.py
python3 quadrature.py
python3 sum_difference/kb72.py
python3 score/check_grid.py
~~~

Grade C exploratory record. Separate implementations checked the two collision examples, the Bernoulli examples, the Hamming balls, the parity calculation and the two Fourier examples. The four tables preserve 590 completed measurement records, including summaries of repeated trials. Two nearly point-mass score rows have an unresolved Gaussian-divergence diagnostic, recorded as JSON null. The integer score fixed points, the general sum–difference estimates and the sampled minimum of $J$ on the integers have no independent validation. No ChatGPT review, Lean formalization or external peer review is recorded. Priority of the finite examples is unverified.
