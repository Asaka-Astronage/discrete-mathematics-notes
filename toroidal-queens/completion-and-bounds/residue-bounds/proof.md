# Toroidal line queens with missing lines

**11 December 2026.** Let $K=n^{d-1}$ and $h=K-|S|$. On every forbidden board in dimension $d\ge3$ we obtain **$Q_d(n)\le K-d$**. In particular, **$Q_3(25)\le622$**. Two-hole completion on an odd cube is the step used here. The [exponential completion bound](../exact-boards/proof.md) strengthens 622 to 621. An independent residue-count bound gives **$Q_3(35)\le1215$**. Williams's conjectured linear deficit throughout the $5$- or $7$-divisible cubes remains open.

**The obstruction to quantizing HLS goes beyond one congruence.** On arbitrarily large $5m$ boards there are signed integer cell weights with line sums zero or one and exactly **18** empty lines in *every* direction. There are corresponding $7m$ examples with **42**. They satisfy all translated HLS integrality tests simultaneously. Their negative cell weights identify an assumption a stronger argument can exploit. The ordinary two-point Fourier LP has optimum exactly **625** on the order-25 cube.

## 1. The exact preprint statements

**HLS v1.** For $d,n>1$, full size is possible exactly when every prime factor of $n$ exceeds $2^d$. Sufficiency uses the kernel of the linear form with coefficients $1,2,\ldots,2^{d-1}$. Its dot product with a signed direction is a nonzero integer of absolute value at most $2^d-1$, hence a unit on an admissible board. The paper's new direction is necessity. Section 4 asks for the maximum once full size fails. [HLS, Theorem 1.1 and §§2–4](https://arxiv.org/html/2611.14754v1) · [Versioned PDF](https://arxiv.org/abs/2611.14754v1)

Use one representative for each $v\sim-v$ in $\{-1,0,1\}^d\setminus\{0\}$ and write $\chi_\xi(x)=\exp(2\pi i\langle\xi,x\rangle/n)$. Call a frequency *blocked* if $\xi\cdot v=0\bmod n$ for some $v$. At full size every $v$-line has sum one. Summing a nontrivial character on the quotient by $\langle v\rangle$ gives $\widehat{1_S}(\xi)=0$ at each blocked nonzero frequency.

Fix a prime $p\mid n$, $p<2^d$. Choose $p+1$ distinct binary vertices $y_0,\ldots,y_p$. HLS construct
$$
g=\sum_{\alpha_0+\cdots+\alpha_p=n-p,\ \alpha_i\ge0}
  \delta_{\sum_i\alpha_i y_i},\qquad M=\sum g=\binom np .
$$
At an unblocked frequency all $z_i=\chi_\xi(y_i)$ are distinct because vertex differences are directions. The transform of $g$ is the complete homogeneous polynomial of **degree $n-p$** at these roots. Its alternant numerator has exponents $0,1,\ldots,p-1,n$. The denominator has exponents $0,1,\ldots,p$. The numerator vanishes since $z_i^n=1$, and the Vandermonde denominator is nonzero. Thus $1_S*g$ has only its constant Fourier coefficient. Its value would be
$$
\frac{KM}{n^d}=\frac1p\binom{n-1}{p-1}\ \in\ \mathbb Z+\frac1p .
$$
The residue follows by reducing the numerator factors $n-j$ for $1\le j<p$ modulo $p$. This contradicts pointwise integrality, at every valuation of $p$. At $n=p$ the kernel is $\delta_0$. Appendix A distinguishes an earlier small-prime-power shadow proof and computational modular incidence certificates from the final argument. [HLS, Lemmas 3.1–3.3 and Appendix A](https://arxiv.org/html/2611.14754v1#S3)

**Williams v4.** Conjecture 5 asserts an **absolute** $c'>0$ such that either $Q_d(n)=K$ or $Q_d(n)\le(n-c')n^{d-2}$. Theorem 9 gives $Q_d(n)\ge(n-c(d))n^{d-2}$ with a dimension-dependent constant. Its construction uses a large-base linear form, a piecewise constant correction assembled by prime powers, and discards points near discontinuities. We use the theorem statement for comparison. Our proofs are independent of this construction. Conjecture 6 is the full-size criterion resolved by HLS. Theorem 7 already excludes full size when $n=\ell m$, $1<\ell<2^d$, $\ell\nmid m^{d-1}$. Equal line sums on the $\ell$-shadow force it to be constant by a collision of two subset sums at each frequency. [Williams v4, §§3–4](https://arxiv.org/html/2404.18237v4) · [Versioned PDF](https://arxiv.org/abs/2404.18237v4)

**A proof-reading qualification for Theorem 9.** In the proof following the statement, v4 says that each residue of $v\cdot y_0$ on the initial hyperplane occurs $O(1)$ times. Taken literally for $d>2$ this is impossible because the hyperplane has $n^{d-1}$ points and there are only $n$ residues. The scale required for its discard estimate is $O_d(n^{d-2})$. Indeed, parameterizing the hyperplane by its last $d-1$ coordinates gives a linear form with at least one fixed nonzero integer coefficient $c$ whenever $v$ is not rationally proportional to the normal. Each fiber has at most $\gcd(c,n)n^{d-2}$ points. This corrects that count and leaves the asserted order of the discard estimate intact. We have not independently certified every step of the published lower construction. [Williams v4, Theorem 9 proof](https://arxiv.org/abs/2404.18237v4)

In dimension two the exact deficit is zero for $\gcd(n,6)=1$, one for $n\equiv2,10\bmod12$, and two otherwise. Williams credits Monsky for constructions. Williams's Lemma 1 gives one-hole completion on an **odd two-dimensional torus** by sums of diagonal labels. Theorem 2 excludes $n-1$ at multiples of 3 or 4. Slicing gives deficit at least $n^{d-2}$ for $2\mid n$ or $3\mid n$, and at least $2n^{d-2}$ for $4\mid n$ or $3\mid n$. HLS §4's references to Williams's Theorem 3 and Conjecture 2 match **v3**. Both concern lower constructions for $Q_d(n)$. The polynomial predecessor is v3 Theorem 4, for $d=3$, $5\parallel n$ and $\gcd(n,6)=1$. [Williams v4, introduction and §§2–3](https://arxiv.org/html/2404.18237v4) · [Williams v3](https://arxiv.org/abs/2404.18237v3)

## 2. Priority of the initial completion theorem

**Verdict.** At-most-one completion follows from classical trade volume on the axes alone, throughout the larger range $h<2^{d-1}$. Existence of the axis completion in ambient dimensions three and four is explicitly prior. The all-dimensional axis step follows by a short slicing induction from the one-hole Latin square result and the trade bound. Once the axes complete, marginal counting and the same trade bound force every diagonal for $h<2^{d-2}$. The initial result is a **queen application of established machinery**. I found no prior statement of the exact all-direction theorem. Priority for its formulation remains unestablished. [initial completion proof](../../README.md) · [Britz–Cavenagh–Sørensen](https://doi.org/10.37236/4726) · [Potapov](https://arxiv.org/abs/1104.1295) · [Trade volumes](https://arxiv.org/abs/1810.02296)

| Source checked | What it establishes for this audit |
|---|---|
| Britz, Cavenagh and Sørensen | Their Latin dimension is our ambient dimension minus one. Theorem 1(4), credited to Horák–Rosa, excludes one-hole maximal partial squares. Corollary 17 and Lemma 18 exclude one- and two-hole maximal partial cubes. Adding entries up to maximality gives existence in exactly the initial note axis ranges for $d=3,4$. Their general Theorem 10 gives symbol-frequency inequalities. [§§2, 4, 7](https://doi.org/10.37236/4726) |
| Donovan, Grannell and Şule Yazıcı | Theorem 3.1 concerns the **minimum** size of a maximal partial hypercube. They also review the upper end of the cube spectrum. Maximality uses coordinate axes. [Paper](https://doi.org/10.1007/s10623-023-01314-5) |
| Cruse and Denley–Öhman | Cruse's finite embedding permits a larger containing order. BCS §2 describes the cuboid result. Denley–Öhman distinguish embedding from same-order extension and study cases with at most $n-1$ **filled** entries under positional hypotheses. I verified Cruse's bibliographic record and later authors' description. The original full text was unavailable. [Cruse record](https://doi.org/10.1016/0097-3165(74)90032-6) · [Denley–Öhman](https://www.lars-daniel.se/papers/latin_cubes_final.pdf) |
| Potapov | The symmetric difference of two distance-two MDS codes is a bipartite unitrade. Proposition 2 gives support at least $2^d$ for a nonempty unitrade in $d$ coordinates. Each side thus has at least $2^{d-1}$ points. This directly subsumes uniqueness conditional on existence. [Paper, §1](https://arxiv.org/abs/1104.1295) |
| Ghorbani, Kamali, Khosrovshahi and **Krotov** | The fourth author of arXiv:1810.02296 is Krotov. The introduction credits earlier proofs of minimum nonzero trade volume $2^t$. Encode a tuple by the block of its coordinate–value pairs. Equal marginals through $t$ coordinates give a trade after cancellation, including multiplicities. the initial note's small-multiset determination lemma follows. [Definitions and historical references](https://arxiv.org/abs/1810.02296) |
| Donovan–Mahmoodian–Ramsay–Street and Bean–Mahmoodian | Defining sets identify a structure in a specified class. Critical sets are inclusion-minimal uniquely completing clues. Bean–Mahmoodian bound their maximum size by $n^2-3n+3$. These results give no existence guarantee for arbitrary dense compatible clues. [Survey, authors' summary](https://doi.org/10.1017/CBO9781107359970.006) · [Bean–Mahmoodian](https://arxiv.org/abs/math/0107159) |
| Klarner, van Rees, Bell–Stevens and Kunt | HLS and Bell–Stevens credit Klarner's affine construction. Bell–Stevens give the full-size conjectures 24 and 25. Kunt distinguishes modular and ordinary boards, defines completion in §1.4, and treats thresholds for **small preplacements** in §4.5.1. The ordinary-board maxima in Kunt §3 cannot certify modular maxima. Klarner's construction was checked through its reproduction and attribution. I did not locate the original scan. [Bell–Stevens](https://doi.org/10.1016/j.disc.2007.12.043) · [HLS §1.1](https://arxiv.org/html/2611.14754v1#S1.SS1) · [Kunt](https://arxiv.org/abs/2406.06260) |
| Bowler–Gillespie and marginal-consistency literature | Searches in the literature, Latin trades, MDS, queens and completion did not identify a joint Bowler–Gillespie theorem on this question. No result is attributed to them. Atserias–Kolaitis explicitly treat compatible bags on simplex facets and show general global consistency can fail. Their schema-level result does not settle the specified small mass. [Atserias–Kolaitis](https://www.cs.upc.edu/~atserias/papers/bag-consistency/bag-consistency.pdf) |

**Deduction behind the verdict.** Two equal-mass multisets of $(d-1)$-tuples with identical one-coordinate-deletion marginals agree when their mass is below $2^{d-2}$. To see the trade bound, cancel common points. For strength $t\ge1$, split on a nonconstant coordinate of the remaining multisets. Each nonempty value yields a nonzero trade of strength $t-1$ on the remaining coordinates. There are at least two values, and the strength-zero minimum is one.

Let $H_i$ be the missing labels for axis $e_i$. Their overlap deleting $i,j$ has multiplicity $n-\#\{s:s_{-i,-j}=b\}$ at $b$. For a splitting coordinate $j$, if its common marginal is concentrated, attach that fixed value to $H_j$. Overlap agreement realizes all other $H_i$. Otherwise each $x_j=a$ layer has strictly fewer than $h$ holes. Lift its axis holes inductively and take the union. The candidate after deleting $j$ agrees with $H_j$ after any further deletion. The trade bound gives equality for $h<2^{d-2}$. This proves the initial note axis step by dimension induction, starting with a one-hole Latin square. The prescribed simple labels exclude repeated points.

For any direction take a pivot $v_k=1$, reversing sign if necessary. Its labels are $L_v(x)=(x_i-v_i x_k)_{i\ne k}$. If $T=S\cup H$ completes the axes, any $d-2$ components of $L_v(T)$ are uniform because they depend on at most $d-1$ coordinates whose grid is covered uniformly, and the nonpivot coordinates in the labels have coefficient one. Subtracting $S$ gives identical $(d-2)$-marginals for $L_v(H)$ and the actual empty labels $B_v$. Thus **any axis completion** respects all queen directions if $h<2^{d-2}$. The smaller range ensuring axis existence is a separate issue. the initial note's axis-only sharpness example permits diagonal attacks.

## 3. Two-hole completion on an odd cube

**Theorem.** For odd $n\ge3$, any placement of $n^2-2$ nonattacking toroidal line queens has a unique full completion.

For each direction $v$, the two missing parallel lines form a pair $B_v$ in the quotient. For any form $w$ used below (it has a coefficient $1$ or $-1$) with $w\cdot v=0$, project this pair by $x\mapsto w\cdot x$. Its multiplicity at $t$ is
$$
 n-\#\{s\in S:w\cdot s=t\}.
$$
Indeed the plane has $n^2$ cells and partitions into $n$ such lines. Every direction lying in that plane gives the same projected pair, with multiplicities. Write $[a]$ for the multiset $\{a,-a\}$ in $\mathbb Z_n$. Translate each coordinate by the negative mean of its two missing values, known from either transverse axis family. Division by two is valid at every odd order.

**The axial pairs fit.** Their one-coordinate projections are $[a],[b],[c]$. On each pair of coordinates the missing labels specify a pairing of the signs. If an amplitude is zero the pairings fit a common opposite pair of points. Otherwise each edge of the coordinate triangle has a correlation sign. Product $+1$ gives a common pair. If the product is $-1$, orient the representatives $a,b,c$ so that all three pairs have opposite signs between their coordinates.

Take a body direction $(s_1,s_2,s_3)$ with signs $\pm1$ and set $y_i=s_i x_i$. Write $A=s_1a,\ B=s_2b,\ C=s_3c$. By comparison with the axial families, the differences $y_1-y_2,y_2-y_3,y_3-y_1$ on a missing body line lie in $[A+B],[B+C],[C+A]$. The selected differences sum to zero. If the three signs agree this forces $A+B+C=0$. Otherwise one of $A,B,C$ vanishes. The second possibility was excluded. The first would have to hold for every body direction. Flipping $s_1$ forces $2a=0$, a contradiction. Thus the axial data come from two points $H=\{u,-u\}$. Orient the coordinates of $u=(a,b,c)$ accordingly.

**Body lines fit the same pair.** Two consecutive signed-coordinate differences give independent quotient labels, with predicted values $[U]$ and $[V]$. Their sum is the third difference up to sign, whose missing pair is fixed by an axis family. Switching the pairing could preserve it only if $[U+V]=[U-V]$. That forces $2U=0$ or $2V=0$, in which case switching gives the identical pair.

**Face lines fit.** Take a face direction supported on the first two coordinates. It is annihilated by both normals $w=(s_1,s_2,\pm1)$ for suitable fixed $s_1,s_2$. Put $A=s_1a,\ B=s_2b,\ C=w_3c$, $T=A+B+C$. The two scalar marginals $[A+B]$ and $[C]$ on those lines are fixed by the axes. If the face pairing differs from the prediction, its $w$-marginal is $[T-2C]\ne[T]$, since both $A+B$ and $C$ must be nonzero.

In the same $w$-plane lie face directions on the other two coordinate pairs. Each can give either $[T]$ or its switched marginal. Plane consistency forces
$$
 [T-2A]=[T-2B]=[T-2C]\ne[T].
$$
In particular $A,B,C$ are nonzero. The first equality gives $A=B$ or $C=0$, by considering the two signs and cancelling 2. Cycling gives $A=B=C$. This must hold for *both* choices of $w_3$, because a switched pairing stays switched upon negating the third coordinate. It would give $2c=0$, impossible. Permuting coordinates covers every face direction. This proof works with zero divisors in $\mathbb Z_n$.

All 13 missing label pairs are therefore the projections of $H$. Their labels are distinct and unused, so adding $H$ preserves independence. The axis labels fix $H$ uniquely, also by the strength-two trade bound.

**Induction.** On odd boards, unique completion holds for $h\le d-1$ for every $d\ge3$. The base case uses the two-hole theorem and the initial note for fewer holes. In Section 2’s slicing deduction, a nonconcentrated coordinate gives layers with at most $h-1\le d-2$ holes. Each layer is itself a queen placement in dimension $d-1$, to which the stronger induction hypothesis applies. A concentrated coordinate gives the lift directly. For $d\ge4$, $d-1<2^{d-2}$, so both the remaining axis and every diagonal follow by trade volume. For even $n\ge4$, the known slice deficit $n^{d-2}$ is at least $d$. At $n=2$ any two distinct points attack. Thus $K-Q_d(n)\ge d$ on every forbidden board for $d\ge3$. If a prime factor is below $2^r$, $3\le r\le d$, slicing in dimension $r$ gives **$K-Q_d(n)\ge r n^{d-r}$**.

The independent checker generates quotient labels and eliminates inconsistent possibilities using plane counts. It covers all centered axial sign types up to coordinate signs and permutations, including zero coordinates and nonunits. Orders 3, 5, 7, 9, 11, 15, 25, 35 and 49 pass. [Checker](verify_two_holes.py) · [Counts](logs/two_holes.txt) · [Higher-dimensional checks](logs/bounds.txt)

## 4. The HLS identity with holes

Let $f=1_S$, and let $E_v$ indicate the union of the $h$ missing lines in direction $v$. Write $P_v$ for averaging over $\langle v\rangle$. The exact replacement for the full line identity is $P_v f=(1-E_v)/n$. For a blocked nontrivial character with $\xi\cdot v=0$ this also gives
$$
 \widehat f(\xi)=-\sum_{b\in B_v}\chi_\xi(b),\qquad |\widehat f(\xi)|\le h. \tag{1}
$$
The character on a quotient label can be evaluated at any representative. This holds separately for every annihilating direction, so a shared frequency constrains all their hole sets.

**All translates of the HLS integrality condition.** Order the $D=(3^d-1)/2$ directions. Put $g_1=g$ and $g_{i+1}=(I-P_{v_i})g_i$. The averages commute. Their complements in product kill every blocked frequency, while $\widehat g$ vanishes at every unblocked frequency. Hence $g_{D+1}=0$ and $g=\sum_i P_{v_i}g_i$. Moving the averages across convolution gives
$$
 n(f*g)(x)=M-\sum_i(E_{v_i}*g_i)(x). \tag{2}
$$
Only $g_1$ has nonzero total mass. In particular the right side must be in $n\mathbb Z$ at **each** $x$. For integer arithmetic put $G_i=n^{i-1}g_i$. The equivalent congruence on the error terms is
$$
 \sum_i n^{D-i}(E_{v_i}*G_i)(x)\equiv M n^{D-1}\pmod {n^D}. \tag{3}
$$
An arbitrary partial placement need not make $f*g$ constant. Its mean alone has no integrality requirement.

**Exact minimum for one evaluation of (3).** At $x=0$, with independently chosen sets of missing labels per direction, the minimum is **one** at every benchmark in the table below. Zero fails by HLS. The witnesses use the first $p+1$ binary vertices in lexicographic order. Directions are the signed vectors with first nonzero entry $+1$, in lexicographic order, and the pivot is their first $+1$.

| $n$ | $p$ | Required value of $f*g(0)$ with no holes | Integer value from the one-hole labels |
|---:|---:|---:|---:|
| 5 | 5 | $1/5$ | 0 |
| 7 | 7 | $1/7$ | 0 |
| 10 | 5 | $126/5$ | 24 |
| 15 | 5 | $1001/5$ | 197 |
| 25 | 5 | $10626/5$ | 2123 |
| 35 | 5 | $46376/5$ | 9259 |
| 35 | 7 | $1344904/7$ | 192126 |
| 49 | 7 | $12271512/7$ | 1753128 |

For example, the 13 missing labels at $n=25$ are $(7,24),(10,3),(5,5),(5,5),(0,10),(0,5),(10,10),(2,9),(0,5),(2,1),(1,1),(1,1),(1,1)$. There is one missing line per family. These choices certify one scalar test. Joint realizability adds conditions. The generator uses modular subset sums. The independent checker counts the kernel coefficients as binary contingency tables, reconstructs the visible part of $f$ by the adjoint line averages in reverse order, and evaluates the convolution by integer dot products. It also tests (2) against direct summation for genuine partial placements. [Order-25 labels with direction keys](logs/scalar_25_5.json) · [All scalar results](logs/hls_verification.txt) · [Independent checker](verify_hls.py)

### Quantitative bound from the full residue shadow

Let $n=pm$, $p<2^d$, and let $F$ count queens in each of the $N=p^d$ residue cells. Every residue line has $m^{d-1}$ physical lines above it. Its $F$-sum is $m^{d-1}$ minus the number of missing physical lines above it. The latter counts are nonnegative and sum to $h$ in each direction. Every nonzero residue frequency is blocked by the binary subset-sum pigeonhole argument. Equation (1) therefore gives $|\widehat F(\xi)|\le h$ on every nonzero frequency, including when $p^2\mid n$.

Write $L=K-h$ and $s=L\bmod N$, $0\le s<N$. Integer cell counts minimize their squared deviation from their mean when they differ by at most one. Unnormalized Parseval gives
$$
 s(N-s)\ \le\ N\sum_x F(x)^2-L^2
       =\sum_{\xi\ne0}|\widehat F(\xi)|^2
       \ \le\ (N-1)h^2. \tag{4}
$$
Put $r=m^{d-1}\bmod p$. For $h\le rp^{d-1}$, use $s=rp^{d-1}-h$ in (4). For larger $h$, the same expanded inequality holds because the unwrapped product on the left becomes nonpositive. In both cases
$$
 \boxed{\quad h^2+(1-2r/p)h\ \ge\ p^{d-2}r(p-r).\quad} \tag{5}
$$
At fixed $d,p$ this gives a residue-dependent constant. At $p\parallel n$, it can grow exponentially with $d$ for fixed $p$. In dimension three, a factor $5\parallel n$ forces $h\ge5$. For $7\parallel n$ the possible nonzero squared residues $r=1,2,4$ force $h\ge7,9,10$ respectively. At $n=35$ use $p=7$, $m=5$, $r=4$. At $n=25,49$ the corresponding $r=0$. The exact minimum for the **entire mod-$p$ shadow system** there is zero because the constant integer shadow $F=m^{d-1}/p$ has all the required full line sums. This explains why the higher-valuation part of HLS needs more than the mod-$p$ shadow. [Integer checks](verify_bounds.py) · [Thresholds](logs/bounds.txt)

For $r>0$ in a cube, a simultaneous nonnegative shadow with bounded deficit is already explicit. Choose a nonattacking $T\subset\mathbb F_p^3$ and put $F=(m^2-r)/p+r1_T$. Each residue-line deficit is either 0 or $r$, and their total per direction is $r(p^2-|T|)$. The next construction realizes these same counts with integer weights on the **original** board and simple physical hole labels.

## 5. Bounded deficit for all translated HLS tests on infinite families

**Signed incidence theorem.** Let $p=5$ or $7$, $m>1$, $\gcd(m,210)=1$, $n=pm$, and $r=m^2\bmod p$. For every nonattacking $T\subset\mathbb F_p^3$ there is an explicit integer function $X$ on $\mathbb Z_n^3$ with every line sum in $\{0,1\}$ and exactly
$$
 h=r(p^2-|T|)
$$
zero lines in each direction. Its mod-$p$ shadow is the nonnegative array at the end of §4. In particular this is an $O_p(1)$ witness even at the full modulus. The array can have large negative entries. With nonnegative integer entries, the same line conditions would force a genuine placement.

**Construction.** Use CRT coordinates $(a,z)\in P\times Z$, where $P=\mathbb F_p^3$ and $Z=\mathbb Z_m^3$. A line is a product of its two factor lines because the step parameter ranges independently in the two factors. For a product function its line sum factors accordingly. Let $C=\{z:z_1+2z_2+4z_3=0\bmod m\}$. Every direction meets $C$ exactly once per line by the unit test in §1. Delete $r$ distinct centers $z_1^*,\ldots,z_r^*$ in $C$ and write $b=1_{C\setminus\{z_i^*\}}$. Its mass is $m^2-r$, divisible by $p$. The $m$-line sums of $b$ are 0 on lines through the centers and 1 elsewhere, with different centers giving distinct lines in each direction.

First construct two rational point arrays with the same desired background line sums $\sum_{z'\text{ on the }m\text{-line}}b(z')$. One is $A(a,z)=b(z)/p$. For the other, set $b_0=b$ and let $b_k$ average $b$ over its first $k$ coordinates, $1\le k\le3$. For each $k$ let $i<j$ be the complementary coordinates and $D_k(a)=1_{\{a_i+2a_j=0\bmod p\}}$. Its $p$-line sum is one in every direction except the axis $e_k$, since a nonzero signed sum on these two coordinates has absolute value at most three. Define
$$
 B(a,z)=b_3/p+\sum_{k=1}^3 D_k(a)(b_{k-1}-b_k)(z).
$$
Each product term has the $m$-line sum of $b_{k-1}-b_k$ in every direction. Along the exceptional axis both the required sum and the product sum vanish by the averaging definition. The constant term contributes $m b_3$, so telescoping verifies the background line sums. Now $pA$ and $m^3B$ are integral because the averages have denominators dividing $m^3$ and the constant term satisfies $m^3 b_3/p=(m^2-r)/p$. Take any integer $c$ with $cm^3\equiv1\bmod p$. Then
$$
 (1-cm^3)A+cm^3B
$$
is integer-valued and retains the background line sums. At each center $z_i^*$ add $1_T(a)$. This gives $X$.

For each direction the missing labels are precisely the product of the $p^2-|T|$ unused labels of $T$ with the $r$ distinct center labels modulo $m$. These physical labels are all simple. Summing over $z$ annihilates every difference $b_{k-1}-b_k$, giving the stated shadow. Every linear incidence congruence valid for integer weights holds, including the integrality of (2) for every translate, every ordering, and every HLS vertex choice. This rules out deriving any uniform diverging deficit on these families solely from integer point weights, binary line occupancies and the incidence equations. Two-point or nonlinear tests involving individual cell values can impose additional conditions.

For $p=5$ use
$$
 T=\{(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)\},
$$
for $p=7$ use $T=\{(t,2t,0):t\in\mathbb F_7\}$. The infinite choices $m=11^j$ for $p=5$ and $m=13^j$ for $p=7$, $j\ge1$, both give $r=1$. These certify the constants 18 and 42. Finite weights below use lexicographically first centers and $0\le c<p$.

| $n$ | $p,m$ | Empty lines per direction | Min and max cell weight | Physical lines individually checked |
|---:|---:|---:|---:|---:|
| 55 | 5, 11 | 18 | $-252,\ 979$ | 39,325 |
| 65 | 5, 13 | 72 | $-1246,\ 4904$ | 54,925 |
| 77 | 7, 11 | 84 | $-182,\ 1048$ | 77,077 |
| 91 | 7, 13 | 42 | $-1811,\ 10507$ | 107,653 |

**Which minimum is exact?** One translated scalar test has exact minimum one on the eight $(n,p)$ tests in §4. The complete residue-line system has exact minimum zero at $n=25,49$. The bounded witnesses above establish upper bounds on the minimum for **simultaneous signed physical incidence**. Its optimum on the infinite families is undetermined. For example it lies between 5 and 18 at $n=55$, and between 7 and 42 at $n=91$, by (4) and the witnesses. The integer-variance proof also applies to signed counts. The true optimal deficit is a different minimization that requires nonnegative integer cell weights. The scalar witnesses cannot establish a small true deficit. [Constructor](make_phantoms.py) · [Independent physical-grid checker](verify_phantoms.py) · [Log](logs/phantom_verification.txt) · [Order-55 weights](logs/signed_55.npz) · [Order-91 weights](logs/signed_91.npz)

## 6. Exact composite Fourier and Lovász bounds

For the Cayley attack graph on $G=\mathbb Z_n^3$, let $\mathcal A$ be the set of nonzero attacking **differences**, including short-period steps on composite boards. Starting from the theta SDP (positive semidefinite $X$, trace one, zeros on edges, maximize the sum of entries), average over translations. Then $X_{xy}=a(y-x)/|G|$, and the characters diagonalize $X$. This gives the exact program
$$
 \max\sum_{x\in G}a(x),\qquad
 a(0)=1,\quad a|_{\mathcal A}=0,\quad \widehat a(\xi)\ge0 .
$$
Use real even $a$. The strengthened program also imposes $a(x)\ge0$ (the Schrijver $\vartheta^-$ or nonnegative Delsarte primal). A placement supplies its normalized difference counts, so both optima bound $Q_3(n)$ from above. Positive-type two-point kernels on this same composite group, including lifted kernels, are covered by the corresponding dual. An integer program or a higher-order moment hierarchy can give a different bound.

| $n$ | $\vartheta$ | Nonnegative Delsarte | Strongest upper bound for actual placements established or reproduced here |
|---:|---:|---:|---|
| 5 | 10 | 10 | **7**, attained, by exhaustive independent-set enumeration |
| 7 | $49/2$ | $49/2$ | **24**, by integrality |
| 10 | 80 | 80 | **56**, by the eight order-five subgroup cosets |
| 15 | 125 | 125 | **125**, also one point per order-three subgroup coset |
| 25 | 625 | 625 | **622**, by §3 |
| 35 | 1225 | 1225 | **1215**, by (5) |
| 49 | 2401 | 2401 | **2398**, by §3 |

The subgroup bound partitions the physical board into cosets of $(n/q)\mathbb Z_n^3$ for $q\mid n$. Each coset contains a copy of the order-$q$ queen graph because an attack in the small graph is a physical attack with step multiplied by $n/q$. At order three all pairs attack. At order five the independent checker fixes the origin by translation and exhausts all compatible larger-index neighbors recursively. Its maximum is seven, attained by the seed in §5. At order 25 the LP cannot improve even the elementary value $625$. Completion and HLS give the upper bound $622$. the initial note's explicit 525-queen placement therefore gives the interval **$525\le Q_3(25)\le622$**. [Order-five recount](logs/bounds.txt) · [the initial note witness](../../inputs/layers25.json)

**Certificate convention.** Average over coordinate permutations, independent sign changes, and simultaneous multiplication by any unit of $\mathbb Z_n$. These preserve attacks and the objective. Both the primal and frequency constraints can thus be indexed by their orbits. Write $w_j$ for a nonzero safe orbit's size and $A_{ij}=\sum_{x\in O_j}\chi_{\xi_i}(x)$. Unit symmetry makes this sum a rational algebraic integer, hence an integer. With the fixed $a(0)$ omitted, the primal is $1+\max w^T x$ with $Ax\ge-\mathbf1$. A dual vector $y\ge0$ certifies the upper bound $1+\mathbf1^T y$ if $-A^T y=w$ for free $x$, or $-A^T y\ge w$ for $x\ge0$. The JSON vectors are sparse lists of representative and rational coefficient. The dual weights are **per frequency orbit constraint**.

HiGHS located candidates. The generator rationalized them, then checked every equality and inequality exactly. A separate implementation reads the JSON, reclassifies every group element, tests attacks from its absolute coordinate residues, and computes each orbit Fourier sum by reducing its exponent histogram modulo $\Phi_n(X)$. It verifies matching rational primal and dual objectives. At $n=25$ this covers all 15,625 characters, and at $n=49$ it covers all 117,649. No solver status or floating-point tolerance is used to certify a bound. [Exact results](logs/lp_verification.txt) · [Order-25 theta certificate](logs/lp_25_theta.json) · [Order-25 strengthened certificate](logs/lp_25_theta_plus_constraints.json) · [Independent checker](verify_lp.py)

## 7. Reproduction and limits

Run the following in this directory. The references link to their original publications. All generated weights, certificates and verification outputs are in [logs](logs/).

~~~sh
PY=python3
$PY hls_scalar.py
$PY verify_hls.py
$PY make_phantoms.py
$PY verify_phantoms.py
$PY fourier_lp.py
$PY verify_lp.py
$PY verify_two_holes.py
$PY verify_bounds.py
~~~

The signed-weight checker works directly on $\mathbb Z_n^3$ with integer accumulators, independently of the constructor's product-coordinate arithmetic. The HLS checker uses a second kernel construction and physical line shifts. The completion proofs and infinite-family construction are algebraic. Finite enumeration tests their identities and representative cases. Literature descriptions are attributed to the specified sources. Unindexed material, the unidentified Bowler–Gillespie lead, and the two historical originals described in §2 limit any priority claim.

The remaining extremal question concerns genuine point sets. Neither (5) nor the signed witnesses determine whether $n^2-Q_3(n)$ diverges for $5\mid n$ or $7\mid n$ with $\gcd(n,6)=1$. A possible strengthening would couple deficits across the $p$-residue fibers using the fact that every fiber contains an actual independent subset. Integer shadow masses alone and the full-board two-point LP at $n=25$ each lose information needed for that approach.
