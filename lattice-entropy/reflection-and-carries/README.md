# Reflection at a stopping pair

A 17-point example on the integers rules out the proposed constant $C=2$ in a comparison between two couplings on an entropy fibre. Under the stronger hypothesis of stopping against every competitor, the reflection defect satisfies a different, positive lower bound. Both statements have short checks below. [Interval certificate](certificate.py) · [Proof of the stopping bounds](stopping-proof.md) · [Carries in bounded torsion](carries.md)

## Two couplings on the same fibre

All logarithms are natural. Let $X,Y,x,y$ be independent, with $x,y$ copies of $X,Y$. Write $U=X-Y$, $V=x-Y$ and $S=X-Y+x-y$. Given $S=s$, $U,V$ have a common marginal $f_s$. Write $H_P$ for entropy under their actual conditional joint law, and $H_Q$ for entropy under $f_s\otimes f_s$. Define

$$
J=I(U:V\mid S),\qquad
B=\mathbb E_s\left[H_Q(U+V)-\tfrac12 H_P(U+V)-\tfrac12 H_P(U-V)\right].
$$

The proposed comparison $(S_Z^\star)$ is $B\le C J$ for every independent input pair. Equivalently, in the notation of the proof, $B=\mathfrak D-(R_1+R_2)/2-g$. Indeed $U-V=X-x$, $U+V=S-(Y-y)$, and $H(U\mid S)+g=H(X+x\mid S)=H(Y+y\mid S)$.

| Group and input weights | Enclosure for $B-2J$ | Strict lower bound for $B/J$ |
|---|---:|---:|
| Integers, tilted binomials | [0.00749985, 0.00749986] | 2.34706249 |
| Two-element group, $(12,1)$ and $(11,1)$ | [0.01013641, 0.01013642] | 2.37356882 |
| Two-element group, both $(9,1)$ | [0.01283570, 0.01283571] | 2.39363912 |

For the first row take weights $\binom{16}{j}$ on $0\le j\le16$. Multiply the even weights by 15 for $X$ and by 14 for $Y$, then normalize each distribution. The other rows give weights at 0 and 1. The existence of a universal larger $C$ is open in this calculation. The examples test the conjecture on arbitrary independent inputs. A counterexample under the additional full stopping hypothesis would require a separate argument.

Run `python3 certificate.py` with standard Python. It counts each quadruple with an integer weight, forms both couplings separately, and expresses each entropy as a rational linear combination of logarithms of positive integers. It encloses each correctly rounded decimal logarithm between adjacent representable decimals and does the remaining arithmetic with rational endpoints. The three assertions verify the bounds in the table independently of the numerical searches.

## Other failed inequalities

Let $A,B_0$ be independent and $A_z$ have the law of $A$ given $A+B_0=z$. An independent copy of this conditional law is denoted by $A_z'$. A proposed sharpening of the entropic Balog–Szemerédi–Gowers bound would give $\mathbb E_z[H(A_z+A_z')-H(A_z)]\le H(A+B_0)-(H(A)+H(B_0))/2$. Even adding a term proportional to $I(A:B_0)$ leaves the following examples.

- In $\mathbb F_2^3$, take $A$ uniform on $\{0,e_1,e_2,e_3\}$ and $B_0$ uniform on the group. Each conditional law of $A$ is unchanged. The sum of two copies has mass $1/4$ at zero and $1/8$ at six other points. The two sides are $3\log(2)/4$ and $\log(2)/2$.
- On the integers, take $p=101$, $A$ uniform on $\{2pj+(j^2\bmod p):0\le j<p\}$ and $B_0$ uniform on $[0,20402)\cap\mathbb Z$. Each nonempty fibre of size $l$ is uniform and Sidon. Its entropy increment equals $\log l-(1-1/l)\log2$ by counting ordered representations. The program verifies the Sidon condition and gives a difference of about $+0.2815767$. The Sidon property also follows for odd prime $p$ by recovering $i+j$ from the quotient of a pair sum by $2p$, then $i^2+j^2$ and $ij$ modulo $p$. At $p=4999$ and $M=2p^2$ the excess exceeds 2 nats. [Integer example](sidon_interval.py)
- A one-sided variant uses just one of the two actual sum or difference entropies in $B$. For a continuous Gaussian input pair, the conditional correlation is $r=(v_2-v_1)/(v_1+v_2)$ for variances $v_1,v_2$. On the sum side the defect is $-\log(1+r)/2$, while $J=-\log(1-r^2)/2$. As $r\uparrow0$ through negative values the ratio diverges. For fixed $r$, increasing the lattice scale in truncated Gaussian sums recovers the continuous entropy differences by Riemann sums (first truncate the standardized tails, then increase the truncation). The symmetrized Gaussian ratio is $1/2$ when the variances differ. [Numerical comparisons](sz_star.py)

## Finite comparisons and verification

The reflection table gives $k$, the conditional information $J$, $R_2$ (column `err_term`), and the independent-fibre distance $\mathfrak D$ (`Dfib`, integer cases). Rows cover eight equal Gaussian widths, unequal widths, parity tilts, dust mixtures, intervals, a Sidon set, Bernoulli and binomial laws, and four characteristic-two controls. An alternate radius is given where tested. The dust mixtures combine all weights at identical sites before evaluating marginal entropy. For the width-eight Gaussian the computed $J$ is about $3.5\times10^{-8}$. Finite-radius agreement measures sensitivity to truncation. These Gaussians fail the necessary point-mass test for $\eta\le1/20$. [Data](reflection.csv) · [Point-mass test](../nonidentical-stopping/README.md)

With Python and NumPy, run `python measure.py iid`, `python measure.py other`, and `python measure.py f2` to reproduce the rows. The four-variable enumeration uses several GB for the largest radius. Run `python check_bsg.py` for the conditional bound, `python sz_star.py` for asymmetric inputs, and `python lprime_gauss.py` for the unconditioned comparisons. [Enumeration](measure.py) · [Fibre checks](check_bsg.py) · [Correlated Gaussians](lprime_gauss.py)

Grade C working record. A separate ChatGPT mathematical review required revisions, accepted the two conditional propositions and the three-variable lemma, and supplied the three finite counterexamples. The certificate was independently implemented and rerun. The Gaussian cases establish neither the existence of a positive stopping pair nor its structure. These deductions use Gowers–Green–Manners–Tao's entropy inequalities. The computations and paper arguments here have no Lean formalization or journal referee report. [Gowers–Green–Manners–Tao](https://arxiv.org/abs/2311.05762) · [Raghavan on the integer problem](https://arxiv.org/abs/2512.11217)
