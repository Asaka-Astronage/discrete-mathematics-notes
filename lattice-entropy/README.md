# Entropy growth along lattice coordinates

For independent lattice-valued inputs, the one-dimensional gain in Haoran Wang’s entropy inequality can be added over coordinates when the corresponding conditional distributions have large entropy. Proposition P below keeps the error for each pair of fibers. The examples describe which nondegeneracy conditions this proof can use. The separate [parity identity](parity.md) relates the entropy increases of a sum and a difference.

## Proposition P

Let $X,Y$ be independent random vectors in $\mathbb Z^d$ with finite Shannon entropies in **bits**. Use the same unimodular coordinate system for both vectors. Write $U_k=X_{<k}$ and $V_k=Y_{<k}$, with empty prefixes at $k=1$. For positive-probability prefixes define

$$M_k(u,v)=\max\{H(X_k\mid U_k=u),H(Y_k\mid V_k=v)\}.$$

Put $g(t)=1/2$ for $t\le1$. For $t>1$ use

$$g(t)=\min\left\{\frac12,\frac{3\log_2 e}{4(t-1)}+\frac34\log_2(1+2^{-(t-1)/2})\right\}.$$

Then, taking the expectation over the product distribution of the two prefixes at each step,

$$H(X+Y)\ \ge\ \frac{H(X)+H(Y)}{2}+\frac d2-\sum_{k=1}^d\mathbb E\,g(M_k(U_k,V_k)).$$

**Proof.** Put $S=X+Y$. The pair of prefixes determines their sum, so $H(S_k\mid S_{<k})\ge H(S_k\mid U_k,V_k)$. In a fixed prefix pair the conditional input coordinates are independent. Wang’s Theorem 1.1 applies when their larger entropy exceeds one bit. The elementary inequality $H(A+B)\ge\max(H(A),H(B))$ gives the other branch of the minimum and covers smaller entropies. Average the resulting bound over the pair of prefixes and sum over $k$. The chain rule gives each input’s full entropy and the entropy of the sum on the left. Finite input entropies ensure that all chain-rule terms are finite. [Wang, Theorem 1.1](https://arxiv.org/html/2609.21459v1#S1.SS2)

**Exceptional fibers.** For $Y=X'$ an independent copy, let $q_k=\Pr\{H(X_k\mid U_k=u)<M\}$, where $u$ is sampled from the prefix law. Both fibers fall below $M$ with probability $q_k^2$. Since $g$ is nonincreasing, the loss in the $k$th coordinate is at most

$$(1-q_k^2)g(M)+q_k^2/2.$$

For fixed $d$, the total loss tends to zero if $M\to\infty$ and each $q_k\to0$. With varying $d$ the sum of the errors must be controlled. Reflection preserves conditional entropy, so the same bound holds for $H(X-X')-H(X)$ under the same fiber hypotheses.

## Where the hypothesis matters

The following examples use natural logarithms. Write $\Delta(X)=H(X+X')-H(X)$.

- Full-dimensional support alone is insufficient. Let $X=(K_n,B)$ with independent $K_n\sim\mathrm{Bin}(n,1/2)$ and $B\sim\mathrm{Bernoulli}(p)$, $0<p<1$. Its support spans the plane and $H(X)\to\infty$. Independence makes the increments add. The first tends to $\tfrac12\ln2$ by the binomial entropy asymptotic; the second is $H(\mathrm{Bin}(2,p))-H(B)$, which tends to zero as $p\downarrow0$. Thus fixed small $p$ works for a gap below $\ln2$ in the limit. [Binomial asymptotic, Wang §1.2](https://arxiv.org/html/2609.21459v1#S1.SS2)
- The fiber condition is sufficient and can fail even when $\Delta>\ln2$. Take $X=(U_m,B)$ with $U_m$ uniform on $\{0,\ldots,m-1\}$ and $B$ an independent fair bit. The triangular sum law gives $\Delta(U_m)=-(2/m)\sum_{j=1}^{m-1}(j/m)\ln(j/m)\to1/2$. The bit contributes $\tfrac12\ln2$. For any first coordinate $aU_m+bB$, either $a=0$ and the first entropy is at most one bit, or $a\ne0$ and the first coordinate together with $B$ determines the input, leaving at most one bit in each fiber.
- Nine finite examples compare binomial products, truncated Gaussian grids, boxes and a line with one point off it. In the last example the exterior point has probability $1/101$ after normalization; the increment is about 0.4089 nats. The numerical projection column tests only the 48 nonzero coefficient pairs with absolute values at most three. [Computation](examples.py) · [Output](examples-results.txt)

## A Beatty graph

Take $K\sim\mathrm{Bin}(400,1/2)$ and $X=(K,\lfloor\sqrt2 K\rfloor)$. Counting all binomial weights and rounding entropy outwards gives

$$0.84439454316180826546 < \Delta(X) < 0.84439454316180826547\quad\text{nats}.$$

For the projection $7x-5y$, the fiber at $-12$ has 15 points with combined probability 0.19992778. Among primitive integer directions, sign identified, 480 directions identify two or more support points. The others are injective. Enumerating the primitive normals to pair differences gives a numerical minimum projected entropy of 1.84894538 nats at $(7,-5)$ and conditional entropy 1.87257772 nats there. The interval for the increment uses integer pair counts and 72-digit outward bounds; the projection entropy comparisons use floating point. [Verifier](beatty.py) · [Output](beatty-results.txt)

A distribution-dependent coordinate can even give two growing entropies along a subsequence. Let $p/q$ run through the convergents of $\sqrt2$, take $n=q^4$, and now set $T=q\lfloor\sqrt2 K_n\rfloor-pK_n$ for $K_n\sim\mathrm{Bin}(n,1/2)$. The coprime coefficients extend to unimodular coordinates. Write $T=(q\sqrt2-p)K_n-q\{\sqrt2 K_n\}$. Since $|q\sqrt2-p|\asymp q^{-1}$, a fixed $T$ restricts $K_n$ to an interval of length $O(q^2)$ and one residue modulo $q$. There are $O(q)$ candidate atoms, each of mass $O(q^{-2})$, so $H(T)\ge\ln q-O(1)$. On $|K_n-n/2|\le q^2\ln q$, which has probability $1-o(1)$ by Chebyshev, $T$ takes $O(q\ln q)$ values. Values of mass below $q^{-3/2}$ therefore have total mass $o(1)$, including the tail. On each remaining fiber the largest conditional mass is $O(q^{-1/2})$. Its entropy diverges uniformly there. This corrects the claim that the Beatty graph has small fibers in every coordinate system. The finite calculation supplies no proof of a limit for its increment.

## Prior work and verification

Tao’s Theorem 1.13 gives the half-bit gain asymptotically for identically distributed high-entropy inputs in torsion-free groups. Wang gives an explicit error for arbitrary independent inputs. Proposition P is a direct application of Wang and the entropy chain rule; Raghavan’s Lemma A.9 records the related fibering principle for entropic Ruzsa distance. Fradelizi, Gavalakis and Rapaport obtain the dimensional gain for iid sums under different hypotheses, including an almost-isotropic log-concave setting. Proposition P gives a sufficient conditional-entropy criterion in the direction of the program in Raghavan §5. It supplies neither a convex-progression covering theorem nor a proof from large marginal entropies of all projections alone. Priority for this explicit fiber formula is unconfirmed. [Tao](https://arxiv.org/abs/0906.4387) · [Raghavan](https://arxiv.org/html/2512.11217v2) · [Fradelizi–Gavalakis–Rapaport](https://arxiv.org/html/2401.15462v3)

Grade C (working corollary of a known theorem). Internal ChatGPT mathematical review requested corrections and accepted the inequality and proof with finite entropies. The exceptional-fiber bound, Beatty interpretation and distinction from existing dimensional bounds incorporate that review. The finite Beatty interval was independently reproduced at publication. There is no Lean formalization or external peer review recorded.

From this directory run `python3 beatty.py` (standard library) and `python3 examples.py` (NumPy). The parity calculation has its own check and verification status.

[Sharp entropy growth from all integer projections](projection-theorem/README.md). Grade B paper proof for fixed dimension, with the threshold examples and the corrected residue argument.

[Projection threshold bounds](projection-theorem/threshold-bounds.md) and [counterexamples for signed stopping conditions](projection-theorem/stopping-conditions.md). Grade C working notes with separate mathematical review and reproducible finite checks.

[Exact stopping conditions, the positive iid gap and local Gaussian and odd-cycle stability](stopping-and-stability/README.md) — Grade C paper deductions and finite computations, with review status for each result.

[Explicit stopping gap for independent lattice marginals, finite conditioning tests and four supporting Lean files](nonidentical-stopping/README.md).

[Reflection bounds for stopping pairs, a certified 17-point counterexample and integer carry identities](reflection-and-carries/README.md).

[Collision-entropy counterexamples, conditional sums and score updates](collision-and-score/README.md). Exact certificates for the ratios 24/25 and 35/36, with four sets of finite experiments and their verification status.

[A coordinatewise minimum with positive distance on the Boolean group](collision-and-score/fixed-point-checks/README.md). Interval bounds for the Bernoulli saddle at $\eta=1/9$ and finite checks for embedded integer Gaussians.

[One-bit descent and the coset-support gap](support-and-descent/README.md) gives the proofs, a finite support enumeration and the unresolved directional inequality. [Finite-group thresholds](finite-group-thresholds/README.md) includes a binomial certificate for all prime cycles of order at least 2053.

[Odd-order entropy thresholds](odd-order-search/README.md) gives the product and point-mass bounds, the fixed-parameter obstruction on prime cycles and the replay of 96 full numerical witnesses.

[Reference laws and entropy minimizers](referenced-minima/README.md) gives the interval-reference first variation and both implications between the two-law threshold and the finite-group entropic Freiman–Ruzsa constant.

[Prime-power entropy thresholds and weighted sums](prime-power-search/README.md) gives the rank-two and rank-three searches, a conditional quadratic subgroup bound and a sparse family with logarithmic growth.

The order of a Latin square supporting a nonconstant scalar cancellation at prime modulus $p$ must be divisible by $p$. Growing-rank product laws also disprove a proposed shortcut from large entropy growth to bounded subgroup distance. [Divisibility proof, product examples and corrected bounds](latin-square-endgame/README.md)
