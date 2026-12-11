# Completing almost-full toroidal queen placements

Integrated manuscript on dense completion, including the side-17 classification and the improved side-25 upper bound of 620. [Paper, Lean proofs and certificate checks](dense-completion/README.md)

[Unique completion, exact maxima through side 10 and residue bounds](completion-and-bounds/README.md)

For a nonattacking placement on a modular board in dimension at least three, a deficit of at most the dimension minus two determines a unique full completion. The proof checks signed diagonals for composite as well as prime orders. Williams’s general deficit conjecture remains open. The full-placement criterion is due to Halberstam, Lee and Schildkraut. Related coordinate-direction completion results are discussed below. [Williams](https://arxiv.org/html/2404.18237v4) · [Halberstam, Lee and Schildkraut](https://arxiv.org/html/2611.14754v1)

Research draft. The gluing and signed-line marginal argument was checked against its stated hypotheses during publication. The finite values have separate implementations. Priority remains unconfirmed. No A/B/C grade or separate ChatGPT referee report is recorded for this release. No Lean proof is recorded.

## Reconstructing missing queens

Let $G=(\mathbb Z/n\mathbb Z)^d$ with $n\ge2$. A direction is a nonzero $v\in\{-1,0,1\}^d$. A line is a coset of $\langle v\rangle$. Its size is $n$ because some component of $v$ is a unit. An independent placement meets each line in at most one point. There are $K=n^{d-1}$ lines in any fixed direction.

**Theorem 1 (unique completion).** Suppose $d\ge3$, $0\le h\le d-2$ and $S\subset G$ is an independent placement of size $K-h$. There is exactly one $K$-point independent placement containing $S$.

The essential issue is whether the holes observed from different directions are the same points. Coordinate projections first give actual candidate points. A separate argument then checks *every* signed diagonal, including on composite boards.

### Two facts about small multisets

A marginal on coordinates $I$ is the multiset of restrictions to $I$, including multiplicities.

**Lemma 1.** Two multisets, each of mass $h$, on a finite product are equal if their marginals agree on all sets of at most $h$ coordinates.

**Proof.** Cancel their common atoms with multiplicity. If a point $x$ remains on the first side, choose for each remaining point on the second side one coordinate where it differs from $x$. At most $h$ chosen coordinates suffice. The projection of $x$ occurs on the first side and nowhere on the second, contradicting equality of those marginals. The zero-mass case is immediate. ∎

**Lemma 2.** On $d\ge3$ coordinate sets, suppose for every $i$ a multiset $H_i$ of mass $h\le d-2$ is given on all coordinates except $i$. If each pair of these multisets agrees on its common coordinates, they are the projections of a unique multiset $H$ of mass $h$.

**Proof.** Uniqueness follows from Lemma 1 since every set of at most $h$ coordinates is contained in a supplied projection. For existence, induct on $h$, simultaneously for all admissible dimensions. The empty family of atoms works at $h=0$. If each one-coordinate marginal is concentrated at one value, every supplied multiset consists of $h$ copies of the corresponding restriction of the same tuple. This includes $h=1$.

Otherwise choose a coordinate $j$ whose marginal takes multiple values. For each occurring value $a$, restrict the projections containing $j$ to $x_j=a$ and erase coordinate $j$. These are compatible one-coordinate-deletion multisets on the other $d-1$ coordinates. Their common mass $h_a$ satisfies $1\le h_a\le h-1\le(d-1)-2$. By induction they have a lift. Restore the label $x_j=a$ and take the multiset union over $a$. This gives all prescribed projections except possibly $H_j$. Its projection omitting $j$ agrees with $H_j$ after any one further coordinate is erased, by the original overlap condition. Those overlaps capture every marginal on at most $h\le d-2$ coordinates of the remaining $d-1$. Lemma 1 gives equality with $H_j$. ∎

### Proof of Theorem 1

Let $\pi_i$ delete coordinate $i$. Each $\pi_i$ is injective on $S$, so the complement $H_i$ of $\pi_i(S)$ in the full $(d-1)$-coordinate grid is a set of size $h$. Projecting it to the coordinates omitting both $i$ and $j$ assigns to each tuple $b$ the multiplicity
$$n-\#\{s\in S:s_{-[i,j]}=b\}.$$
This expression is symmetric in $i,j$. Lemma 2 gives $H$ with projections $H_i$. Since each $H_i$ is simple, $H$ has no repetitions. Its points are disjoint from $S$ because even one common coordinate-deletion projection is impossible. Thus $T=S\cup H$ projects bijectively onto every coordinate-deletion grid.

Fix any queen direction, choosing its sign so that $v_k=1$ for some $k$. A line in this direction is specified by its label
$$L_v(x)=(x_j-v_j x_k)_{j\ne k}.$$
Indeed, equality of labels is equivalent to the two points differing by $(x_k-y_k)v$. There are $h$ unused labels for $S$. Denote their set by $B_v$.

For a subset $I$ of at most $h$ label components, their values involve at most $h+1\le d-1$ original coordinates, namely $I\cup\{k\}$. Choose an original coordinate outside that union. Deleting it maps $T$ bijectively onto a full $(d-1)$-coordinate grid. On that grid each prescribed restriction of the label occurs exactly $n^{d-1-|I|}$ times. One can freely choose $x_k$ and all other unspecified coordinates, and then each $x_j$ for $j\in I$ is forced. The same multiplicity holds in the full grid of line labels.

Subtract the contributions of $S$ from both counts. On the point side the result is the $I$-marginal of $L_v(H)$ counted with multiplicity. On the line side it is the $I$-marginal of $B_v$, since $S$ has distinct labels. By Lemma 1, $L_v(H)=B_v$ as multisets. Thus $T$ uses every label exactly once in every direction. Any full completion has to induce the same axis holes, and Lemma 2 already gives their unique lift. ∎

### Consequences and the limit of the proof

- **Forbidden boards.** If a prime divisor of $n$ is less than $2^d$, the full placement is impossible by Halberstam–Lee–Schildkraut. Theorem 1 therefore gives $Q_d(n)\le n^{d-1}-(d-1)$. For example $Q_3(25)\le623$, improving the direct full-size obstruction $624$. This gives an upper bound only. [Full-placement criterion, Theorem 1.1](https://arxiv.org/html/2611.14754v1#S1)
- **Slicing.** If $3\le r\le d$ and $n$ has a prime divisor less than $2^r$, fix $d-r$ coordinates. Each of the $n^{d-r}$ slices is an independent $r$-dimensional placement. Summing the preceding upper bound gives $Q_d(n)\le n^{d-1}-(r-1)n^{d-r}$. In particular a factor 5 or 7 gives deficit at least $2n^{d-3}$. For factors 2 or 3 use the stronger known two-dimensional slicing bound. At $d=3$ and smallest bad prime 5 or 7, the new uniform deficit here is two, while Williams asks for a deficit linear in $n$. [Williams, §3](https://arxiv.org/html/2404.18237v4#S3)
- **Exact enumeration identity.** Let $A(t)$ count labeled independent $t$-sets on the specified board. For $0\le h\le d-2$, $A(K-h)=\binom Kh A(K)$. Each way of deleting $h$ points from a full solution gives a distinct partial placement, and Theorem 1 accounts for every partial placement. This identity also applies when both counts vanish.
- **Sharp limit for the coordinate argument.** Start with the array $\sum x_i=1\pmod n$, remove the $d$ unit vectors, and insert the origin. All axis lines are still used at most once. The deficit is $d-1$. On deleting coordinate $i$, the missing labels are exactly the $d-1$ unit vectors in the remaining coordinates. A missing point would have to project to a unit vector on every facet. Its coordinates must all be 0 or 1. Summing the projected Hamming weights gives $(d-1)\operatorname{wt}(x)=d$, impossible for $d\ge3$. This proves sharpness of the axis-only gluing threshold. Full queen independence imposes additional diagonal constraints, so the optimal threshold for queens may be higher.

## Exact small orders

**Theorem 2.** $Q_3(5)=7$. One optimal set is
$$\{(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)\}.$$

**Finite proof.** Translate any nonempty solution to contain the origin. For a coordinate difference modulo 5 write its circular absolute length as 0, 1 or 2. A pair is nonattacking exactly when its differences include both 1 and 2. The displayed witness passes this test on every pair. To establish the upper bound, enumerate compatible subsets containing the origin. In the first enumeration, form all forbidden displacement vectors $tv$ directly. At a node, take each available point in increasing order, retaining only later points compatible with it. Each set containing the origin appears once, following its unique increasing path. The counts are below. [Enumeration](cube5.py) · Run log

| Number of queens | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 or more |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sets containing the origin | 1 | 72 | 1,452 | 10,504 | 28,458 | 25,824 | 5,712 | 0 |

The second proof uses the circular-length test to build the conflict graph on the 72 points compatible with the origin. Its independent-set polynomial satisfies $P_U(z)=P_{U\setminus\{a\}}(z)+zP_{U\setminus N[a]}(z)$ with $P_\emptyset=1$. The cases exclude or include $a$. Exact integer recursion gives the first seven entries above as the coefficients in degrees zero through six. Adjoining the origin proves the bound again. By translation symmetry, the number of optimal placements on the labeled torus is $125\cdot5712/7=102000$. This counts placements before quotienting by symmetries. [Independent implementation](verify.py) · Output

**Theorem 3.** $Q_d(4)=2^{d-1}$ for $d\ge1$, and $Q_{2k}(5)=5^k$ for $k\ge1$.

**Order four.** Two different points with equal parity vectors attack with step 2. Two with complementary parity vectors attack with step 1. Hence at most one queen can use each complementary pair of parity vectors. For equality take every $(b_1,\ldots,b_{d-1})\in\{0,1\}^{d-1}$, put $b_0=b_d=0$, and set $x_i=b_i+2b_{i-1}$. For two different binary strings let $j$ be their last differing position. The $j$-th displacement is odd and the $(j+1)$-st is 2. A queen move modulo 4 cannot have both lengths. This attains the upper bound, including the singleton at $d=1$. ∎

**Order five.** The direct product of $k$ copies of $\{(t,2t):t\in\mathbb F_5\}$ gives the lower bound. A differing block has both circular lengths. For the upper bound take the pentagon kernel $f(0)=1$, $f(\pm1)=(\sqrt5-1)/2$, $f(\pm2)=0$. Its Fourier coefficients are $1+(\sqrt5-1)\cos(2\pi j/5)\ge0$, with coefficient $\sqrt5$ at zero. The product kernel $F(x)=\prod_i f(x_i)$ vanishes on every nonzero difference of an independent placement $S$. Fourier inversion, with unnormalized Fourier coefficients, gives
$$|S|=\sum_{x,y\in S}F(x-y)
=5^{-d}\sum_\xi \widehat F(\xi)|\widehat{1_S}(\xi)|^2
\ge 5^{-d/2}|S|^2.$$
This proves the upper bound for all $d$ and equality for even $d$. For odd $d=2k+3$, taking a product with the seven-point witness gives $7\cdot5^k\le Q_{2k+3}(5)\le\lfloor5^{k+3/2}\rfloor$. The pentagon bound and its two-coordinate construction are classical. [Lovász, “On the Shannon capacity of a graph,” IEEE Trans. Inf. Theory 25 (1979), 1–7](https://doi.org/10.1109/TIT.1979.1055985)

## An explicit placement on the order-25 cube

The completion theorem and a whole-layer construction give the concrete interval **$525\le Q_3(25)\le623$**. Here is the lower certificate. For each pair $(x,b)$ in the following list place all 25 queens $(x,y,2y+b)$, reducing coordinates modulo 25.

```text
(0,21) (1,14) (2,8)  (5,4)   (6,11)  (7,22)  (8,16)
(9,7)  (10,2) (11,12) (12,19) (13,23) (14,5)  (15,15)
(16,10) (17,1) (18,20) (19,6) (20,13) (23,9) (24,3)
```

Within a layer a nonzero displacement has last two coordinates $(t,2t)$. It is a queen move only if $2t$ is $0,t$ or $-t$ modulo 25, all impossible for $t\ne0$. Between two layers let $u$ be the nonzero first-coordinate difference. A conflict would require the second- and third-coordinate differences each to belong to $\{0,u,-u\}$. Substitution gives $b'-b=su$ for some $s\in\{-3,-2,-1,0,1,2,3\}$. Equivalently a conflict arises exactly when two rows agree in some column $b-sx$: every $s$ in that range can be written as $e_z-2e_y$ with $e_y,e_z\in\{-1,0,1\}$. The 21 entries are distinct in every such column. The independent checker also expands the entire placement and tests all pairs and all line families. The walk starts from a piecewise-linear construction, then exchanges whole layers. Neither its stopping point nor the choice of parallel layers is an upper certificate. I found no directly comparable order-25 table and make no record claim for 525. [Seed search](layers25.py) · [Local exchange search](layer_walk.py) · [Witness](inputs/layers25.json) · Independent checks


## Prior work and scope of verification

| Question | Evidence |
|---|---|
| Does the reasoning rely on a field, distinct diagonal families, or generic holes? | The label proof uses a pivot equal to $1$ after changing sign. Coincident direction families at $n=2$ can be tested more than once without changing the result. The checker includes holes sharing coordinates and a composite side $121$. At $d=2$ the positive-hole range of Theorem 1 is empty. Two-dimensional odd-order one-hole extension is already known. [Williams, v1, Lemma 8](https://arxiv.org/html/2404.18237v1#S3) |
| Could a known result subsume the axis step? | Yes in low dimensions. In ambient dimension four, Britz, Cavenagh and Sørensen already exclude one- and two-hole maximal partial Latin cubes (Corollary 17 and Lemma 18). Their constraints are the axis constraints here. Small-multiset determination also overlaps the classical minimum-volume theory of trades. The extra claim here is that the reconstructed holes satisfy all queen diagonals. [Maximal partial Latin cubes, §7](https://researchcommons.waikato.ac.nz/server/api/core/bitstreams/fe010ae4-dbe5-4313-b10b-da4cb539905b/content) · [Ghorbani et al., trade volumes](https://arxiv.org/abs/1810.02296) |
| Could general marginal consistency be prior art? | The local-to-global problem for bags has an established literature, including counterexamples on cyclic schemas. Lemma 2 imposes a small *integer mass* on the boundary facets of a simplex. I did not find an earlier exact statement of that threshold, and do not claim priority for the lemma in isolation. [Atserias–Kolaitis, *Structure and Complexity of Bag Consistency*](https://arxiv.org/abs/2012.12126) |

## Reproduction

Run from this directory with Python 3 and NumPy.

```sh
python3 cube5.py
python3 verify.py
python3 marginal_audit.py
python3 small_orders.py
python3 check_layers.py
```

The two cube enumerations use different representations. The order-25 check verifies all 525 points by pairs and line classes from the [layer witness](inputs/layers25.json).

[Selected verification output](checked-output.txt)
