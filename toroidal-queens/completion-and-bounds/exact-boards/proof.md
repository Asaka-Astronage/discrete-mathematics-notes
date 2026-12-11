# Unique completion and exact small boards for toroidal line queens

11 December 2026. Write $K=n^{d-1}$ and $M_d=(3^d-1)/2$. A queen line on $G=(\mathbb Z/n)^d$ is a coset of $\langle v\rangle$, where $v$ is a nonzero vector with entries in $\{0,1,-1\}$. We identify $v$ and $-v$. Independence means at most one point per line.

**Results.** Every placement with deficit at most $2^{d-1}-1$ completes uniquely for $d\ge3$, $n\ge3$. Including side two gives the sharp all-side guarantee $2^{d-1}-2$. On the two smallest valid cubes the exact threshold is **11**. The exact maxima $Q_3(n)$ for $n=6,7,8,9,10$ are **8, 19, 28, 27, 52**. At side 25 the global bounds are **525 to 621**. Sections 1–3 give the completion proofs, §4 the abstract-hole tests, §5 the small-board certificates, and §6 the order-25 restriction and searches.

We restrict the single-level $h^*(d,n)$ to $0\le h\le K$. Otherwise negative placement sizes make the property vacuous for arbitrarily large $h$. The *initial interval* requires the property at every deficit from zero through its endpoint. All lower guarantees here hold throughout an initial interval. Where we give an exact single-board threshold we also rule out every later level. On a forbidden board there are no full placements, so both definitions give exactly $K-Q_d(n)-1$. The guarantee on such a board is a nonexistence statement. The full-size criterion used below is due to Halberstam, Lee and Schildkraut. The initial note gave the all-side guarantee $d-2$. [Primary paper, Theorem 1.1](https://arxiv.org/html/2611.14754v1#S1) · [the initial note](../../README.md)

The uniqueness implication also follows from the lower bound for the support of a nonempty unitrade in Potapov, Proposition 2. The existence of a compatible full placement requires a separate argument. The example at side two accounts for sharpness of the uniform all-side statement. [Potapov](https://arxiv.org/abs/1104.1295)

## 1. An exponential completion guarantee

**Theorem 1.** For odd $n\ge3$ and $d\ge2$, an independent placement of size $K-h$ has a unique full completion whenever $0\le h\le H_d=2^{d-1}-1$. For even $n\ge4$ the same assertion holds for $d\ge3$.

**Base dimension.** On the odd two-dimensional torus, a placement of size $n-1$ misses a row $a$ and a column $b$. The sum of all residues is zero modulo $n$. Thus the missing labels in the directions with invariants $x+y$ and $x-y$ equal $a+b$ and $a-b$, respectively. The point $(a,b)$ fills all four directions and is forced. This is the odd one-hole observation of Williams. [Williams, §3](https://arxiv.org/html/2404.18237v4#S3)

**Choosing a thin slice.** In dimension $d$, define $m_i(a)=n^{d-2}-|S\cap\{x_i=a\}|$. These nonnegative integers sum to $h$ for every $i$. There are exactly $m_i(a)$ missing lines in that slice for each horizontal direction, meaning a direction with $i$th component zero. If $h>1$, some coordinate has at least two positive $m_i(a)$. Indeed, if every coordinate deficit were concentrated at one value, then, for any axis $e_j$, every one of its $h$ missing labels would have all its coordinates $i\ne j$ fixed at those values. Distinct missing labels cannot do this. Choose a positive slice of smallest mass in a split coordinate. Its deficit is at most $\lfloor h/2\rfloor\le H_{d-1}$. When $h=1$, any positive slice also meets the lower-dimensional bound.

**Forcing a slice point in all transverse directions.** By dimension induction the selected slice has a unique internal completion. Take any point $p$ that this completion adds. Every horizontal queen line through $p$ is empty in $S$. Fix a transverse queen direction $v$. Identify its quotient of line labels with the selected slice by taking the unique intersection of each $v$-line with the slice. This identification uses only that $v_i=\pm1$.

For each horizontal direction $w$, the coset $p+\langle v,w\rangle$ contains $n$ lines of direction $v$ and $n$ lines of direction $w$. Both counts of occupied lines equal the number of points of $S$ in the coset. The $w$-line through $p$ is empty, so some $v$-line there is empty. In the quotient this says the set of $h$ missing $v$-labels meets the horizontal line $p+\langle w\rangle$ for **every** $w$.

The $M_{d-1}$ horizontal lines of these directions through $p$ intersect pairwise only at $p$. Indeed, a nonzero multiple of a signed direction has the same support as that direction. On a common support, inconsistent relative signs would force $2t=0$, impossible for a nonzero step on an odd board. Consequently, if the $v$-label of $p$ were occupied, the missing labels would contain at least $M_{d-1}$ different points. For $d\ge3$,
$$h\le 2^{d-1}-1 < (3^{d-1}-1)/2=M_{d-1}.$$
Thus $p$ is addable in direction $v$. Applying the argument to every transverse $v$ makes $S\cup\{p\}$ independent. Every full completion fills each slice to $n^{d-2}$ and therefore contains $p$, by internal uniqueness. Induct on $h$ in the same dimension after adding $p$, starting at $h=0$. This proves existence and uniqueness, including on odd composite boards. In dimension three there are four horizontal tests for each of nine transverse directions.

**Even sides and sharp uniformity.** An even $n\times n$ torus cannot have $n$ queens. Were both coordinate columns and a difference column permutations, the sum of the differences would be both zero and $n/2$ modulo $n$. Slicing into two-dimensional boards therefore gives deficit at least $n^{d-2}\ge2^{d-1}$ for $n\ge4$, $d\ge3$. At $n=2$ every pair attacks, so $Q_d(2)=1$ and $h^*(d,2)=2^{d-1}-2$. This proves the stated sharp uniform threshold over all sides. In particular the guarantee for $d=3$ is two for all sides and three for sides at least three.

**Forbidden-board consequence.** If $n\ge3$ has a prime factor below $2^r$ with $3\le r\le d$, apply Theorem 1 to all $n^{d-r}$ coordinate $r$-slices and use full-size nonexistence in each. This gives
$$Q_d(n)\le n^{d-1}-2^{r-1}n^{d-r}.$$
For the order-25 cube this is $625-4=621$. On valid boards Theorem 1 also gives the labeled counting identity $A(K-h)=\binom Kh A(K)$ throughout its range, by deleting points from full placements. [Full-size obstruction](https://arxiv.org/html/2611.14754v1#S3)

## 2. A finite upper limit in fixed dimension

**Trades.** For odd $n$, two distinct full solutions differ in at least $M_d$ points on each side. Pick $q$ in one difference. The other full solution supplies a point on each of the $M_d$ lines through $q$. None belongs to the intersection of the solutions, and the points are distinct by the odd-order support argument above. A trade measures ambiguity. The following construction measures failure of existence.

**Proposition.** For $d\ge3$ and every prime $p>M_d$, there is an uncompletable placement of deficit $M_d-1$. In particular, the fixed-dimensional initial completion interval stays bounded along these prime sides length, even on valid prime boards.

Take the full hyperplane $F$ with normal $(1,2,4,\ldots,2^{d-1})$ over $\mathbb F_p$. Its dot product with a queen direction is nonzero because the highest binary weight exceeds the sum of the lower ones and the absolute sum is $<p$. For a point $q\notin F$, delete its $M=M_d$ blockers from $F$ and insert $q$. To reach full size with these survivors would require $M$ points outside $F$, including $q$. All deleted points attack $q$. Each outside point in a completion must have exactly the same set of $M$ blockers in $F$.

Use affine coordinates $(b,z)$ with $F=\{z=0\}$ and $q=(0,1)$. Write $A\subset F$ for the blockers of $q$. The blockers of $(b,z)$ are $b+zA$ by line intersection. The scalar-affine maps preserving $A$ form a group. They all fix its centroid as $p>M$, and for each nonzero scalar there is at most one such map. In coordinates centered at the centroid, they act by scalar multiplication. If the group has order at least $M$, the orbit of any noncentral member of $A$ has size at least $M$. It must be all of $A$, and lies on one affine line. But the $d$ blockers from the coordinate axes through $q$ are affinely independent: their displacements from $q$ are nonzero multiples of different basis vectors. This contradicts $d\ge3$. Hence fewer than $M$ outside points have the required blocker set. This proves the proposition without classifying full solutions. It bounds the initial interval, without assuming monotonicity of an arbitrary single-level property.

## 3. Exact completion thresholds and trades at sides 11 and 13

**Theorem 2.** $h^*(3,11)=h^*(3,13)=11$. The least deficit of a maximal uncompletable placement on either board is 12. The minimum one-sided volumes of full-solution trades are **110** and **156**, respectively. The symmetric differences have twice those sizes.

The proof uses two small finite facts. The scripts implement exact integer and set operations. At both sides all full solutions are affine planes $z=ax+by+c$. This full-solution classification and its counts were already published by Allison, Yee and McGaughey. The dense-slice fact below concerns *partial* boards. [Allison, Yee and McGaughey, “Computer Search”](https://www.allisons.org/ll//AlgDS/Recn/Queens3D/)

| Side $p$ | Full planar layer patterns | All full cubes | Dense layers $k$ needed | Normalized completable $k$-layer patterns | Outside plane | Maximum common blockers of a compatible outside pair |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 88 | 264 | 6 | 6,048 | 0 | 4 |
| 13 | 4,524 | 624 | 8 | 38,016 | 0 | 4 |

**Finite fact I, dense slices.** If each of $k=p-5$ different parallel coordinate layers contains at least $p-1$ queens of an independent placement, the completed layers all belong to a single full affine queen plane. Each layer completes internally by the two-dimensional base case. The table counts the resulting patterns of completed layers, permitting deletion of at most one point per layer and counting each pattern once regardless of deletion choices. Translate one chosen layer to $x=0$ and its completed value at $y=0$ to zero. The counts are for all $k$-layer patterns containing this normalized layer, with its slope free.

The first search generates every toroidal layer permutation, then grows sets of completed layers. Two candidate layers must be compatible after at most one deletion on each. At gap one the first deletion is normalized to $(y,z)=(0,0)$ by translation. Other gaps follow by common dilation in the prime field. Pairwise permission is only a filter. For each selected collection, the search covers *all* cross-layer attack edges by deleting at most one vertex per layer, branching on either endpoint of an uncovered edge. A collection survives exactly when there is a simultaneous choice of deletions. All surviving $k$-layer collections pass the affine-plane test. [Enumerator](dense_rows.py) · [Side 11](logs/dense11.txt) · [Side 13](logs/dense13.txt)

The second implementation starts with *actual* punctured layers. Enumerating exactly one puncture suffices because a full layer can always be punctured. It enumerates permutations independently, fixes the first hole at the origin, normalizes a second layer to gap one, and finds partners by intersecting a forbidden-cell mask with each full planar permutation. Zero hits allow any puncture and one hit forces the puncture. If the first two layers determine a valid plane it seeks a third outside it before extending the remainder. Otherwise it tests whether the pair can occur in any $k$-layer collection. The remaining search either selects a compatible layer in a slice or skips that slice. No exception survives. Independently, each of the 24 or 48 valid plane slopes gives $\binom{p-1}{k-1}$ patterns in the table. Distinct planes cannot share two full layers. A third enumeration stacks full layers without punctures and reproduces the published counts. [Independent dense check](check_rigidity.py) · [11 log](logs/check_rigidity11.txt) · [13 log](logs/check_rigidity13.txt) · [Full-board enumeration](full_layers.py) · [Full counts](logs/full_layers.txt)

**Finite fact II, blockers.** For any full affine plane $F$, every outside point attacks 13 different points of $F$. Two distinct nonattacking outside points have at most four such points in common. For the check, translate the plane to $z=ax+by$, translate parallel to it, and dilate all coordinates to place the first outside point at $(0,0,1)$. Enumerate all valid $(a,b)$ and all choices for the second point. The first implementation intersects each of the 13 lines with $F$ algebraically. The second generates attack displacements and counts candidates attacked from the first point's blockers. [Line-intersection calculation](plane_stability.py) · [Overlap table](logs/plane_stability.txt) · [Displacement check](verify_results.py) · [Independent checks](logs/verify_results.txt)

**From the finite facts to completion.** Suppose $h\le11$. At most five $x$-layers have two or more holes, so all the dense $x$-layers belong to one full plane $F_x$. If there are more than $k$, apply finite fact I to overlapping $k$-subcollections: two common completed layers determine the plane. The same holds in the $y$ orientation, giving $F_y$. Their dense slices meet in at least $k(k-1)>p$ queens, since each dense $x$-slice has at most one missing $y$ value. Distinct affine planes over $\mathbb F_p$ share at most $p$ points. Thus $F_x=F_y=F$.

Let $s=|S\setminus F|$. Every outsider lies in one of at most five sparse $x$-layers and one of at most five sparse $y$-layers. No two have the same $(x,y)$, so $s\le25$. For $s>0$ let $U$ be the union in $F$ of their blocker sets. The sum of the multiplicities on $U$ is $13s$, and the sum of their squares is at most $13s+4s(s-1)$. Cauchy–Schwarz yields
$$|U|\ge\frac{169s}{4s+9}\ge s+12\qquad(1\le s\le25).$$
The second inequality follows from $169s-(4s+9)(s+12)=4(s-1)(27-s)$. All of $U$ is missing from $F$, so $h\ge |U|-s\ge12$, a contradiction. Therefore $S\subset F$. Since $|S|>p$ and every full solution is affine, the completion is unique.

**First obstruction and all later levels.** Insert one outside point into $F$ after removing its 13 blockers. The resulting independent placement has sizes 109 and 157. A different compatible outside point shares at most four of the deleted blockers, so it cannot be added. Each removed point attacks the insertion. This proves maximality; enumerating every unused board point checks it directly. Three noncollinear survivors in $F$ and the inserted outsider form an affinely independent four-set. Retaining it gives an uncompletable subset of every size from four up to the size of the obstruction. For sizes zero through three take a subset of the common line of two nonparallel full planes. This supplies ambiguity at every remaining level. Finally, nonparallel full planes meet in exactly $p$ points, parallel ones are disjoint, and multiple valid slopes exist. Thus the minimum one-sided trade is $p^2-p$. [Side-11 obstruction](witnesses/maximal_11.json) · [Side-13 obstruction](witnesses/maximal_13.json) · [Maximality and trade checks](logs/verify_results.txt)

## 4. Abstract compatible hole families

We use an explicit compatibility condition. For each direction $v$, choose a **set** $B_v$ of $h$ affine $v$-lines. For each pair $v,w$, their multisets of images in $G/\langle v,w\rangle$ must agree. For actual placements this follows because the two line families have equally many occupied and equally many total lines in each coset. A lift is a set of $h$ points whose line projections are exactly the specified sets. At odd sides a lift, if it exists, is unique for $h<M_d$: an atom absent from a second lift would require a distinct second atom on each of its $M_d$ lines.

**Theorem 4 (abstract prime guarantee, sharp at side five).** On every cube of prime side $p\ge5$, every pairwise-compatible simple family of mass $h\le3$ lifts uniquely. At mass four the assertion fails already at $p=5$. Here the inputs need only be compatible line sets; the proof never assumes an underlying placement.

For $j=1,2,3$ and $\alpha\cdot v=0$, each view defines the homogeneous polynomial
$$f_{v,j}(\alpha)=\sum_{L\in B_v}(\alpha\cdot x_L)^j,$$
where $x_L$ is any point of $L$. Compatibility gives agreement on every intersection of two dual planes $v^\perp,w^\perp$, since the linear form there is constant on cosets of $\langle v,w\rangle$.

These polynomials are restrictions of a single homogeneous polynomial $F_j$ on the three-dimensional dual space. To see this, projectivize the dual planes to 13 lines. In the following order the numbers of distinct points at which each new line meets the preceding union are $0,1,2,3,4,4,4,4,4,4,5,6,6$. The triples below are normals.

```text
(0,0,1)  (0,1,-1)  (1,-1,-1)  (1,0,-1)  (1,1,0)  (1,-1,1)
(0,1,0)  (0,1,1)   (1,-1,0)   (1,0,0)   (1,0,1)  (1,1,-1)  (1,1,1)
```

The coincidence test for two intersections on a new line is the vanishing of a three-by-three determinant of these normals. Its truth is the same over every $\mathbb F_p$, $p\ge5$, as over the rationals. Every such integer determinant has absolute value at most four: the maximum on $[-1,1]^9$ occurs at a sign matrix by separate linearity, where the determinant is divisible by four and has absolute value at most $3^{3/2}<8$. The intersection counts are also independently checked by listing projective points. [Rational intersection calculation](moment_order.py) · [Independent finite-field check](check_moments.py) · [Counts](logs/check_moments.txt)

Extend the polynomial from the first line arbitrarily to the ambient space. For each of the next three lines, its intersections with previous lines are distinct. The discrepancy on the new line vanishes at all these points. If their number exceeds $j$ the discrepancy is zero. Otherwise it is divisible on that line by the product of the previous line equations. Extend the quotient arbitrarily to a homogeneous ambient polynomial and add its product with the old equations to the ambient interpolation. This corrects the new line and preserves the old ones. On all subsequent lines agreement at four distinct points already forces equality in degree at most three. This proves the assertion about $F_j$.

As in §1, some coordinate $z$ has a singleton positive slice when $1\le h\le3$. For abstract data, the distribution of this coordinate is read from any horizontal view containing $z$ as a label component; compatibility makes it the same in those views. If all coordinate distributions were concentrated then every axis view would have only one possible label. For mass greater than one this contradicts simplicity. A nonconcentrated distribution of mass at most three has a singleton.

Write $a$ for its singleton value and $P(Z)$ for the polynomial which is one at $a$ and zero at the other occupied levels. Lagrange interpolation gives degree at most two. For each horizontal form $r=X,Y,X+Y,X-Y$, the horizontal line view annihilating $r$ reports the pairs $(r,z)$. The singleton's reported $r$ value equals $\sum rP(z)$ in that view. These four reported values respect linearity in $r$. Indeed, for $j=0,1,2$, the coefficient of $t$ in $F_{j+1}(Z+tr)$ is $(j+1)\sum r z^j$ in the corresponding view. The coefficient is a directional derivative, linear as a function of $r$, and $j+1$ is invertible. Taking the linear combination specified by $P$ proves the claim.

Consequently the singleton lines in all four horizontal views concur at $(x,y,a)$, with diagonal labels $x+y$ and $x-y$. In every transverse view the same four-line argument as §1, now using only pairwise compatibility, forces the label of this point. Remove the point's label from each view; the remaining family is simple and compatible. Induction on the mass gives a lift, and the $h<M_3$ argument gives uniqueness.

| Side | Mass | Compatible families | Lifting families | Conclusion |
|---:|---:|---:|---:|---|
| 3 | 1 | 27 | 27 | Unique lifts |
| 3 | 2, 3, 4, 5 | 0 at each mass | 0 at each mass | No compatible input |
| 5 | 1 | 125 | 125 | Unique lifts |
| 5 | 2 | 4,500 | 4,500 | Unique lifts |
| 5 | 3 | 60,500 | 60,500 | Unique lifts |
| 5 | 4 | At least one nonlifting family | — | Explicit family with no common candidate |
| 5 | 5 | At least one nonlifting family | — | Explicit family with no common candidate |

For the positive counts, enumerate the $h$-subsets of the $n^2$ labels in each of 13 views. Index each choice by its histogram on every shared plane normal, intersect the permissible choices as each view is selected, and test surviving families against all common candidate points. The second program encodes binary line membership, equal threshold counts in each shared plane, and the condition that every board point misses at least one selected line family. If this system is unsatisfiable at each mass up to $h$, every compatible family up to that mass lifts: peel a common point and its 13 labels, which preserves compatibility. At side 3 the resulting point sets of size two or more cannot exist. At side 5 a separate displacement count gives the same labeled totals at masses two and three. [Histogram search](abstract.py) · [Side 3 counts](logs/abstract3.txt) · [Side 5, mass 2](logs/abstract5_2.txt) · [Side 5, mass 3](logs/abstract5_3.txt) · [SAT encoding](abstract_sat.py) · [Independent point counts](logs/audit_counts.txt)

At masses four and five the saved witnesses list every direction and one representative point for each selected line. The clean checker expands each line, checks all 78 pairwise quotient histograms directly by cosets, and intersects the 13 unions of lines. The intersection is empty. Thus four is the exact first failure of this abstract compatibility test **at side five**. This does not produce an actual placement of size $25-4$: the true maximum there is seven. Pairwise line-label consistency, existence of a partial placement realizing the complements, and existence of two full completions are three different questions. [Four-hole certificate](witnesses/phantom_5_4.json) · [Five-hole certificate](witnesses/phantom_5_5.json) · [Verification](logs/verify_results.txt)

**The same abstract obstruction occurs at side 25.** More generally, embed the side-five points in side $5m$ by coordinatewise multiplication by $m$. Represent each selected line by its scaled representative and take the entire line of the original signed direction on the larger board. Each line meets the embedded subgroup in exactly its original five scaled points, by the unit pivot. Distinct labels remain distinct. A pairwise matching of small-board lines within cosets of a two-direction span maps to a matching within the corresponding large-board cosets. The three axis views force any common candidate into the embedded subgroup, where the original example has none. This proves nonlifting at masses four and five for every multiple of five, including odd composites. A purely pairwise gluing theorem at mass four therefore cannot lower the order-25 upper bound further without additional information about the placement. [Order-25 mass four](witnesses/phantom_25_4.json) · [Order-25 mass five](witnesses/phantom_25_5.json) · [Direct checks](logs/verify_results.txt)

## 5. Exact small boards

| $n$ | $Q_3(n)$ | $n^2-Q_3(n)$ | $h^*(3,n)$ | Labeled witness |
|---:|---:|---:|---:|---|
| 2 | 1 | 3 | 2 | [1 point](witnesses/small_2.json) |
| 3 | 1 | 8 | 7 | [1 point](witnesses/small_3.json) |
| 4 | 4 | 12 | 11 | [4 points](witnesses/small_4.json) |
| 5 | 7 | 18 | 17 | [7 points](witnesses/small_5.json) |
| 6 | **8** | 28 | 27 | [8 points](witnesses/packing_6_0_0_0.json) |
| 7 | **19** | 30 | 29 | [19 points](witnesses/slices_7_19.json) |
| 8 | **28** | 36 | 35 | [28 points](witnesses/packing_8_0_0_0.json) |
| 9 | **27** | 54 | 53 | [27 points](witnesses/packing_9_0_0_0.json) |
| 10 | **52** | 48 | 47 | [52 points](witnesses/packing_10_0_0_0.json) |

All nine boards are forbidden. A maximum placement on each is a maximal uncompletable placement of least deficit. At sides two and three the whole graph is a clique. The side-four and side-five upper bounds are from the initial note. At side six, partition by the three coordinates modulo two. Each of the eight classes is a scaled copy of the side-three board and contains at most one queen. At side nine the same argument modulo three gives 27 classes. The witnesses attain both bounds. [the initial note small-board proofs](../../README.md) · [Witness checks](logs/verify_results.txt)

**Sides seven and eight, first upper proof.** To test size $t$, put a largest $x$-layer at zero. Its size $k$ is at least $\lceil t/n\rceil$. Enumerate every independent two-dimensional pattern, using the fact that a pair is safe exactly when its differences include at least two distinct nonzero circular lengths. Canonicalize the first layer by translations in its plane, coordinate reflections, exchange of its coordinates, and common unit dilation of the whole cube. These are queen-board symmetries. Cap all other layers at $k$. After a row pattern has been selected, delete exactly the incompatible patterns from each remaining layer. Across a gap $g$, a forbidden pair has both remaining differences in $\{0,g,-g\}$. The sum of largest surviving pattern sizes bounds the remaining capacity. Branch over all patterns large enough to meet the target. This gives the following integer subproblems. [Search](slice_bound.py) · [Side 7 exclusion](logs/slices7_20.txt) · [Side 8 exclusion](logs/slices8_29.txt)

| Side | Planar layer population by size, starting at zero | Tested cube size | Result |
|---:|---|---:|---|
| 7 | 1, 49, 588, 2,156, 2,450, 882, 196, 28 | 20 | Exhausted |
| 8 | 1, 64, 1,152, 7,168, 16,384, 13,312, 3,072, 0, 0 | 29 | Exhausted |

**Independent upper proofs.** At side seven the second program generates attacks directly as multiples of signed directions. It enumerates planar patterns by include/exclude, covers the largest possible first layers by their orbits, and uses Boolean variables for individual queens with unary cardinality constraints. All 11 largest-layer cases exclude 20, including one case whose residual universe is already too small. At side eight there is a different partition into 32 cliques. Map a point first to its residue $r$ modulo four and identify $r$ with $r+(2,2,2)$. Within a class, equal residues give only zero or four in each displacement coordinate, and complementary residues give only $\pm2$. A 29-set would use 29 of the classes. The three unused classes have 14 cases up to actual board symmetries. Choose one representative in a designated occupied class by translation in the kernel of the class map. Boolean line conflicts and one occupancy clause per required class are unsatisfiable in all cases. An independent row scan also reproduces the planar populations above. [Second program](verify_small.py) · [Side 7 SAT log](logs/verify7.txt) · [Side 8 SAT log](logs/verify8.txt) · [Planar count audit](logs/audit_counts.txt)

**Side ten.** Each of the eight coordinate parity classes is a scaled side-five board and has capacity seven. To attain 53, at least five classes must attain seven. The first search enumerates the 102,000 labeled optimal order-five patterns, normalizes one full class to parity zero, and takes representatives for its pattern under translations, coordinate permutations, signs and common unit scaling. These transformations lift to the order-ten cube, with the even translation chosen by the Chinese remainder theorem. There are 12 first-pattern cases. Distribute the remaining total deficit of three among the seven other classes. For two classes with parity difference $g$, any attacking step is odd. The modulo-five displacements vanish off the support of $g$ and have a common circular length on its support, including the all-zero possibility from step five. This predicate filters the other seven-point patterns and the candidate cells in shorter classes. The finite search exhausts every profile at 53. The verified 52-point construction proves equality. [Profile search](ten_deficit.py) · [Exclusion log](logs/ten53.txt)

The independent proof builds the conflict neighborhoods from all signed moves modulo ten. It first generates the 5,712 rooted seven-sets at side five and translates them. It fixes only five required full classes, leaving the other three unrestricted. For each compatible five-class choice, point counts and greedy partitions into conflict cliques bound the residual capacity. When these bounds permit 18 more points, a separate point-level SAT encoding checks them. All first-pattern cases exclude 53. [Independent proof](check_ten.py) · [Verification log](logs/check_ten.txt)

**Higher-dimensional side five.** $Q_4(5)=25$ as in the initial note. The product of two copies of $(t,2t)$ attains it; the [Lovász pentagon bound](https://doi.org/10.1109/TIT.1979.1055985) gives $Q_d(5)\le5^{d/2}$. An unrestricted exchange search gives **$41\le Q_5(5)\le55$**, raising the supplied lower bound of 35. The saved 41 points pass all 121 line projections as well as the direct pair test. The elementary upper bound follows from the positive Fourier kernel $f(0)=1$, $f(\pm1)=(\sqrt5-1)/2$, $f(\pm2)=0$. Its product over coordinates vanishes on all nonzero independent differences, and its trivial Fourier coefficient in dimension $d$ is $5^{d/2}$. [Four-dimensional witness](witnesses/fourdim5.json) · [Five-dimensional witness](witnesses/five_code.json) · [Search](five_code.py) · [Checking log](logs/verify_results.txt)

## 6. The order-25 cube

**Global interval.** The upper bound is 621 by Theorem 1. A 525-point witness is given by taking every $(x,y,2y+b)$ modulo 25 for the following $(x,b)$ and every $y$. This is an independently generated certificate attaining the initial note lower bound.

```text
(1,10) (2,16) (3,22) (5,11) (6,1) (7,19) (8,15)
(9,8) (10,23) (11,3) (12,12) (14,7) (15,0) (17,20)
(18,4) (19,9) (20,24) (21,17) (22,13) (23,6) (24,21)
```

In these 21 layers $x$ and each of the seven expressions $b-sx$, $-3\le s\le3$, are separately distinct. These conditions suffice because a cross-layer attack has $\Delta y,\Delta z\in\{0,\pm\Delta x\}$. Within each layer $(\Delta y,2\Delta y)$ prevents attacks. [Expanded witness](witnesses/packing_25_0_1_2.json) · [Direct pair and line checks](logs/verify_results.txt)

**Theorem 3, exact periodic ceiling.** Among all order-25 cube placements invariant under translation by a vector of order 25, the maximum is **525**. This includes full parallel layers of *any* primitive direction. It gives a restriction on how to improve the global lower bound.

First consider period $(0,1,2)$. The problem reduces to choosing cells $(x,b)$ in a $25\times25$ array, with the eight separate distinctness conditions just given. At most one cell may use each low-digit pair $(x,b)\bmod5$. If the $x$ values coincide this follows from the first condition. Otherwise, two cells of equal low digits have $\Delta x=5t$ with $t$ a unit modulo five, and $s=-3,\ldots,3$ cover all possible slopes $\Delta b/\Delta x$ in $\mathbb F_5$. A 22-cell pattern consequently omits exactly three of 25 low-digit pairs. For each set of three omitted pairs, the remaining classes have 25 high-digit choices apiece. Require at least one choice in each, imposing pairwise conflicts for equal column labels. Adding multiples of five to the two coordinates fixes one high-digit choice. Translations, simultaneous unit dilations and reflection of $b$ reduce the missing triples to 16 cases. Kissat excludes all 16. A second implementation fixes one empty cell at zero, enumerates 40 cases using transformations fixing that hole, groups Boolean conflicts by the eight column labels, and excludes all 40 with CaDiCaL. [Layer SAT](lift25.py) · [First log, exit 20 means UNSAT](logs/lift25.txt) · [Independent layer proof](check_layers25.py) · [Second log](logs/check_layers25.txt)

For an arbitrary order-25 period $v$, the step $5v$ already attacks if $v\bmod5$ lacks either nonzero circular length 1 or 2. Such a period permits no nonempty placement. Conversely, if the reduction contains both lengths, the cyclic orbit has no internal conflict: a hypothetical attack from a unit multiple reduces to an attack modulo five, and a multiple of five reduces to the same test after division by five. The admissible periods have 23 classes under signed permutations and rechoosing a generator by unit multiplication. Quotient by $\langle v\rangle$ using a unit pivot. The quotient is $(\mathbb Z/25)^2$ and its forbidden differences are precisely the images of queen moves. As before, each low-digit class has capacity one. Indeed, it is enough to check that the quotient forbidden set contains $5(\mathbb Z/5)^2\setminus\{0\}$; this is checked for all direct cases. Equivalently, two such selected orbits would include two parallel five-point lines in the same lifted side-five cube, contradicting $Q_3(5)=7$.

For 16 period classes an invertible two-by-two matrix embeds all eight forbidden directions of the solved slope-two quotient in the new quotient. The stored matrices map $(0,1),(1,s)$, $-3\le s\le3$, to forbidden directions. This transfers the ceiling of 21 orbits. For each of the other seven classes, quotient translations and unit dilations give 26 cases of three missing low cells. All 182 Boolean instances exclude 22 orbits. Independently, another program partitions the *original* cube into orbits, projects explicitly generated moves by dictionary lookup, checks coverage of every admissible period by the 23 representatives, and tests every multiple of each embedded direction. In the seven direct cases it uses a different normalization, with one hole fixed, and a different SAT solver for 72 cases per period. Thus no order-25 translational symmetry can exceed 21 orbits; the displayed construction attains 21. [Matrices](logs/orbit_embeddings.json) · [Matrix search](orbit_bounds25.py) · [Quotient SAT](all_layers25.py) · [Exclusions](logs/all_layers25.txt) · [Independent orbit checker](check_periods.py) · [Independent log](logs/check_periods.txt)

**Variable-slope layers.** Even a union of whole layers $(x,y,a_x y+b_x)$ with arbitrarily varying slopes cannot exceed 525. Independence within a layer forces $a_x\equiv\pm2\pmod5$. If two slopes differ modulo five, their difference is a unit modulo 25, so the graphs intersect at a common $(y,z)$ in their two layers. All slopes thus agree modulo five. Suppose slopes differ modulo 25 between layers separated by $u$. When $5\nmid u$, the allowed offsets $(e_z-a_{x'}e_y)u$ with $e_y,e_z\in\{-1,0,1\}$ cover every residue modulo five. Choose the offsets to match the intercept difference modulo five. The resulting equation for $y$ has coefficient $a_{x'}-a_x$ of gcd five with 25, so it has a solution, giving a cross-layer attack. Thus layers in different $x$ residue classes must have identical slope modulo 25. If at least two residue classes occur, every slope is identical and Theorem 3 applies. Otherwise there are at most five layers.

**Unrestricted lower search.** Individual-point insertions, neutral exchanges, and integer packing repairs were run on the 15,625-point board. Further tests allowed an independently chosen order-five orbit in each occupied low-digit cell or used truncated lattices. None of the reported constructions increases 525. A timed-out SAT run is not an exclusion; in the residue search exit code 0 denotes an unresolved instance. The verified periodic upper bound requires a period of order 25 and leaves both the unrestricted and order-five-periodic optima open. [Point repair](point_repair.py) · [Unrestricted exchange log](logs/drift25.txt) · [Neutral repairs](neutral25.py) · [Order-five search](residue25.py) · [Order-five log](logs/residue25.txt) · [Variable-height phase search](phase25.py) · [Truncated-lattice search](lattice25.py)

## Reproduction and scope

The exchange heuristic is compiled from the included C++ source. SAT upper proofs use exact Boolean search; floating-point MILP is used only to propose placements. Witness certification uses both direct circular lengths and pivot-based line labels. The independent scripts do not import the search or its conflict logic. Prior-art attribution above covers the full-board classifications, the odd planar one-hole lemma and the initial note inputs. No priority claim is required for the finite or general proofs.

```sh
PY=python3
clang++ -std=c++17 -O3 walk.cpp -o walk
$PY full_layers.py
$PY dense_rows.py 11 6
$PY dense_rows.py 13 8
$PY check_rigidity.py 11 6
$PY check_rigidity.py 13 8
$PY plane_stability.py
$PY moment_order.py
$PY check_moments.py
$PY abstract.py 3 1 2 3 4 5
$PY abstract.py 5 2 3
for n in 3 5; do for h in 1 2 3 4 5; do $PY abstract_sat.py "$n" "$h"; done; done
$PY scale_phantoms.py
$PY slice_bound.py 7 20
$PY slice_bound.py 8 29
$PY verify_small.py 7
$PY verify_small.py 8 29
$PY ten_deficit.py 53
$PY check_ten.py 53
$PY lift25.py 0 24 4
$PY check_layers25.py
$PY orbit_bounds25.py
$PY all_layers25.py kissat 8 0,1,7 1,1,2 1,1,3 1,1,7 1,3,4 1,3,7 1,5,7
$PY check_periods.py
$PY audit_counts.py
$PY verify_results.py
```

The remaining central questions are the first failing deficit on general valid cubes beyond 11 and 13, the sharper odd-side guarantee in higher dimensions, and the unrestricted value at side 25. In particular a mass-four abstract counterexample cannot set the actual completion threshold without an independent placement producing its line complements.
