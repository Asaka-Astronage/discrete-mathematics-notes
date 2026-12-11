# Dense partial placements of toroidal line queens

## Abstract

A full placement on the $d$-dimensional torus of side $n$ has $n^{d-1}$ nonattacking queens. Let $h^*(d,n)$ be the greatest $H$ such that every placement of deficit at most $H$ has a unique full completion, and put $M_j=(3^j-1)/2$. For every $d\ge3$ and every prime $p>M_d$ we prove
$$
M_{d-1}\le H_d\le h^*(d,p)\le M_d-2.
$$
Thus $h^*(d,p)=\Theta(3^d)$ uniformly in these primes, within a factor of three. The lower guarantee begins $4,14,44,134,404,1214$ and holds on every odd side at least three. Its base case uses a classification of four-point planar trades over residue rings. The upper bound follows by replacing all blockers of a single point in a Klarner hyperplane. In dimension three the upper endpoint $M_3-2=11$ is attained at $p=11,13,17$, including the two primes outside the strict prime range of the sandwich. Finite layer enumeration proves that the 2,040 known affine placements exhaust the full toroidal placements at side 17. Consequences include a deficit of at least five on every forbidden odd cube and the interval $525\le Q_3(25)\le620$.

## 1. Introduction

A toroidal queen moves by any multiple of a signed edge or diagonal direction of the unit cube. Let $Q_d(n)$ be the largest size of a set of mutually nonattacking queens on $(\mathbb Z/n\mathbb Z)^d$. A parallel class of axial lines gives the upper bound $K=n^{d-1}$. Halberstam, Lee and Schildkraut [HLS] proved that, for $d,n>1$, equality is possible precisely when every prime factor of $n$ exceeds $2^d$. We call these boards admissible and the others forbidden. Their §4 asks for the maximum on forbidden boards. Their appendix reports a search using AlphaEvolve at side 25 without a numerical bound. The planar problem goes back to Pólya [Polya] and Monsky [Monsky]. Shapiro [Shapiro] places the line conditions in the setting of generalized Latin squares on the torus.

Write $h=K-|S|$ for the deficit of an independent placement $S$. A full completion is an independent $K$-set containing $S$. Define $h^*(d,n)$ as the largest integer $0\le h_0\le K$ for which every placement at **each** deficit $0\le h\le h_0$ has exactly one full completion. On a forbidden board $h^*(d,n)=K-Q_d(n)-1$, since the first occupied level already fails. On an admissible board failure can mean either zero completions or several.

**Sandwich theorem.** Let $d\ge3$, $M_j=(3^j-1)/2$ and let $p>M_d$ be prime. With the explicit integers $H_d$ of Theorem 2,
$$
M_{d-1}\le H_d\le h^*(d,p)\le M_d-2.
$$
Since $M_d=3M_{d-1}+1$, the endpoints are within a factor of three uniformly in $d$ and $p$. The lower argument constructs missing queens by completing a slice and counting empty transverse lines. For the upper obstruction a single outsider imposes incompatible requirements on a full hyperplane. At $d=3$, the numeric endpoint 11 is exact at sides 11, 13 and 17 by Theorem 4.

| Result | Range | Conclusion |
|---|---|---|
| Theorem 1 (A) | Odd cubes, $n\ge3$ | Four holes always complete uniquely |
| Theorem 2 (B) | Odd sides, $d\ge4$ | Completion through $H_d\ge M_{d-1}$ |
| Theorem 3 | Primes $p>M_d$ | A placement of deficit $M_d-1$ has no completion |
| Theorem 4 (C) | $p=11,13,17$ | Exact threshold 11 and minimum trades $110,156,272$ |
| Theorem 5 | $p\mid n$, $p<2^d$ prime | An integral variance bound on the residue shadow |

Williams [Williams4] proved the planar one-hole lemma (Lemma 1, Lemma 5 in [Williams3]). Theorem 7 excludes full size when $n=\ell m$, $1<\ell<2^d$ and $\ell\nmid m^{d-1}$. Conjecture 5 predicts a deficit $\Omega(n^{d-2})$ with an absolute implied constant on forbidden boards. Theorem 9 gives the complementary lower construction $Q_d(n)\ge n^{d-1}-O_d(n^{d-2})$. Section 6 quantifies the residue-shadow argument for Theorem 7.

In the axial directions a full placement is a distance-two MDS code. After cancellation, two such codes give a bipartite unitrade. Potapov's Proposition 2 [Potapov] gives support at least $2^d$, hence one-sided volume at least $2^{d-1}$. See also Ghorbani, Kamali, Khosrovshahi and Krotov [GKKK]. This already gives uniqueness conditional on existence for $h<2^{d-1}$. Section 2 strengthens the one-sided volume to $M_d$ using the queen directions. The completion problem requires existence. In the axis-only setting Britz, Cavenagh and Sørensen [BCS] exhibit maximal partial Latin cubes with three holes for orders $n\ge21$ (Latin cubes use four tuple coordinates).

Allison, Yee and McGaughey [AYM] classified the full cubes at 11 and 13 and gave the valid-slope criterion. We use “affine” for their linear solutions, allowing a constant intercept. Pearson and Pearson [PP] counted the 2,040 linear solutions at 17. Kunt [Kunt, Table 7] records that count as a lower bound. Our contribution at 17 is completeness, the exact dense completion threshold and the resulting minimum trade. This answers the toroidal case at side 17 of Kunt's Open Question 3. The question for the ordinary cube remains open there. Kunt's $qc(n,d)$ measures extension of sparse preplacements at the opposite end of the size range.

## 2. Preliminaries, plane counting and block propagation

Write $R=\mathbb Z/n\mathbb Z$. A direction is a vector $v\in\{0,1,-1\}^d\setminus\{0\}$ modulo reversal. There are $M_d$ signed classes. A queen line is a coset of $\langle v\rangle$ and has size $n$ since $v$ has a unit entry. Independence means at most one queen on each line. For every direction a placement of deficit $h$ misses exactly $h$ lines. In an odd-order pencil, lines of different directions meet only at the center. Indeed a nonzero step has the support of its direction. On equal supports, incompatible signs would require $2t=0$ for a nonzero step $t$. In particular if $q$ belongs to one full placement and is absent from a second, the latter meets all $M_d$ lines through $q$ in distinct points absent from the first. This proves the queen-specific one-sided trade bound.

**Planar facts.** On an odd square $\sum_{t\in R}t=0$. With a single missing row $a$ and column $b$, summing occupied labels gives the missing diagonal labels $a+b$ and $a-b$. Thus $(a,b)$ is the unique possible and valid addition [Williams4]. For even $n$, a full square would give a permutation of differences with sum both zero and $n/2$ modulo $n$. For $3\mid n$, summing $(x+y)^2+(x-y)^2=2x^2+2y^2$ on a full square gives $2\sum t^2=0$, whereas $n(n-1)(2n-1)/3$ is nonzero modulo $n$. These are Pólya's obstructions [Polya]. Monsky determined the planar maxima [Monsky]. In particular an odd square with $3\mid n$ has deficit at least two by the one-hole lemma. Slicing gives deficit at least $2n^{d-2}$ on these boards, and at least $n^{d-2}$ at even sides.

**Missing lines in a plane.** A coordinate slice has capacity $n^{d-2}$ and its deficit counts the missing lines of any horizontal direction there. The slice deficits sum to $h$ in each orientation. A slice $x_i\pm x_j=c$ is also an intrinsic $(d-1)$-torus after eliminating $x_j$. Its intrinsic signed directions are precisely the physical horizontal directions. The normal component of every transverse queen direction is $\pm1$ or $\pm2$, hence a unit when $n$ is odd. Projection along such a direction $v$ identifies its missing lines with a set $B_v$ of $h$ points in any chosen slice.

Suppose all horizontal lines through $p$ in this slice are empty. For a horizontal direction $w$, the map $(u,t)\mapsto p+uw+tv$ is injective because the normal coordinate determines $t$ and a unit coordinate of $w$ then determines $u$. Its image $P$ thus has $n$ lines of each family, with one intersection per pair. Thus the two counts of missing lines in $P$ both equal $n-|S\cap P|$. In particular $B_v$ meets the horizontal line through $p$ of direction $w$. If the transverse line through $p$ is occupied, call $v$ blocked at $p$. Its projected missing labels must then meet each of the horizontal rays (whole lines with their common center removed) separately.

In a cube at $h=4$, a blocked $v$ spends all four labels in this way. Each of the four planes $P$ has exactly one hole. The unique empty horizontal and $v$-lines there meet at a point $r\ne p$ on the horizontal line through $p$. Every further transverse queen direction $v'$ in $P$ has its unique empty line there through $r$. To check this even for nonunit differences between direction slopes, use coordinates $(u,t)$ on $P$ in the basis $(w,v)$, with origin $p$. The third direction normalizes to $(c,1)$. Its labels are $u-ct$, all residues once among the $n$ parallel lines. The missing value is $u_r-ct_r$ by the residue sum in the one-hole row and column families. Since $v'$ crosses the horizontal line just once, its line through $p$ is occupied. **Blocked status propagates** from $v$ to $v'$.

Here slopes are the two within-slice components after normalizing the transverse component to one. For a coordinate plane the normalized transverse directions have a $3\times3$ grid of slopes. Moving one step in either grid coordinate changes the direction by a horizontal axis. Thus one blocked direction forces all nine. For $x+y=c$, the transverse slopes in coordinates $(x,z)$ and time $x+y$ are
$$
 (0,j),(1,j)\ (j=-1,0,1),\qquad (1/2,j/2)\ (j=-1,0,1).
$$
The first six form a connected rectangle under horizontal and vertical steps. Each remaining slope joins $(0,0)$ by a horizontal or diagonal step. The corresponding physical directions lie in the same plane with a horizontal queen direction, so propagation again reaches every transverse direction.

**A uniform bound over all sides.** For odd $n$ the same pencil count gives completion through $2^{d-1}-1$ by induction from the planar lemma. If $h>1$ and every coordinate has a single deficient level, the $h$ missing labels along any axis have all their other coordinates fixed, contradicting simplicity. In a split coordinate some positive slice has deficit at most $\lfloor h/2\rfloor\le 2^{d-2}-1$. A singleton suffices for $h=1$. Complete the slice internally. Each proposed point must occur in any full completion, and every blocker would need $M_{d-1}>h$ missing labels. Adding the point and inducting on $h$ gives the assertion. At even $n\ge4$, $d\ge3$, the planar deficit bound makes this range vacuous. On the two-element torus every pair attacks, so $Q_d(2)=1$ and $h^*(d,2)=2^{d-1}-2$. Sharpness of the all-side guarantee $2^{d-1}-2$ is attained only via the degenerate side $n=2$. For the restricted family $n\ge3$ the sharp uniform threshold remains open.

## 3. Four-hole unique completion on odd cubes

**Theorem 1 (four-hole completion).** Every independent placement of deficit at most four on an odd cube of side at least three has a unique full completion.

If $3\mid n$ the planar slicing bound gives $h\ge2n>4$. We may therefore assume $\gcd(n,6)=1$. For $1\le h\le3$, some coordinate slice is a singleton (has deficit one). For $h>1$, concentration at a single level on every axis would force all missing axial labels in any view to be the same, contrary to simplicity. Any split of mass two or three has a singleton. Its planar completion point has four empty horizontal lines. The pencil count forces every transverse line there to be empty since there are fewer than four missing labels. Add the point and repeat.

At $h=4$, suppose there is no addable point. If no coordinate slice is a singleton, each axis has at most two deficient levels. The four distinct missing $z$-lines must occupy a complete $2\times2$ rectangle in $(x,y)$. Its four values of $x+y$ include a singleton. Indeed for nonzero increments $a,b$, the four translated sums are $0,a,b,a+b$. The only possible equalities are $a=b$ and $a=-b$, which cannot both hold at odd order. Counting missing $z$-lines gives deficit one in that tilted slice. Its planar completion point must be blocked somewhere, hence in the $x$-direction by propagation. The plane spanned there by the $x$- and $z$-directions has deficit one by the four-label count. This is a coordinate singleton after all.

Now each coordinate singleton has an internal completion point blocked in **all nine** transverse directions. Both perpendicular coordinate planes through it are singletons by the same plane count. In the bipartite graph of missing $z$-lines, the vertices are deficient $x$- and $y$-levels, and the edges are the distinct missing pairs $(x,y)$. The edge from any degree-one $x$-vertex leads to a degree-one $y$-vertex because its $y$ is the ordinate of the internally forced point. The reverse holds by symmetry, as does the corresponding statement in the other axial graphs. Thus the three margin distributions have a common positive number $s$ of singleton levels. If $s=1$ or $2$, each side of the graph has only one nonsingleton vertex left, yet the residual simple graph needs respectively three or two edges. Three singletons would already force a fourth. **All four levels are singletons on every axis.**

Complete the four deficient $z$-layers internally, writing their four proposed points as $(x_i,y_i,z_i)$, with the $z_i$ distinct. For each $a=-1,0,1$, project along $v=(a,0,1)$ to obtain
$$
 A_a=\{(x_i-a z_i,y_i):1\le i\le4\},\qquad B=B_v .
$$
In each horizontal direction $w$, the line counts of $A_a$ and $B$ agree, with multiplicities. The four proposed points represent exactly the four missing horizontal $w$-lines. Grouping those lines by planes parallel to $v,w$ gives the assertion. Every proposed point is blocked in direction $v$, so its projection is absent from $B$. The four lines through each projection each meet $B$ exactly once. This also proves that the projections are distinct with simple counts in every one of the four horizontal views. Thus $A_a,B$ form a disjoint four-against-four planar trade for the directions horizontal, vertical and the two diagonals.

**Four-point trade lemma.** Over $R$ with $\gcd(n,6)=1$, either side of such a trade is a square in the algebraic sense that, after centering, its points are
$$
 (u,v),\quad(-u,-v),\quad(-v,u),\quad(v,-u).
$$
Here centering subtracts the coordinate means, using the inverse of 4.

Index both sides by their common, distinct $x$-values. Let $\pi,s,t$ match points of the first side to the second in their $y,x+y,x-y$ labels. At each index $i$ the tuple $(i,\pi(i),s(i),t(i))$ is a permutation of four indices because the sides are disjoint and lines through a point intersect only there. Relabel indices simultaneously and allow interchange of $s,t$ by reflection of the $y$-axis. The table lists all possibilities up to these operations. Its coverage can be checked by taking the 24 permutations of 0123 in each column, retaining triples with four distinct entries in every row, and minimizing each triple over the 24 relabelings and the two diagonal orders. The class sizes sum to the 24 retained triples.

| $\pi$ | $s$ | $t$ | Size | Elimination pivots | Rank | Minor gcd |
|---|---|---|---:|---|---:|---:|
| 1032 | 2301 | 3210 | 6 | $1,-1,-1,1,-2,4$ | 6 | 8 |
| 1032 | 2310 | 3201 | 6 | $1,-1,-1,-1$ | 4 | 1 |
| 1230 | 2301 | 3012 | 12 | $1,-1,-1,1,-3,3$ | 6 | 9 |

The full list follows. Each entry encodes $\pi/s/t$ by the images of 0123, with class numbers in representative order.

| Class 1 | Class 2 | Class 3 | Class 3 (continued) |
|---|---|---|---|
| 1032/2301/3210 | 1032/2310/3201 | 1230/2301/3012 | 2310/1032/3201 |
| 1032/3210/2301 | 1032/3201/2310 | 1230/3012/2301 | 2310/3201/1032 |
| 2301/1032/3210 | 2301/1230/3012 | 1302/2031/3210 | 3012/1230/2301 |
| 2301/3210/1032 | 2301/3012/1230 | 1302/3210/2031 | 3012/2301/1230 |
| 3210/1032/2301 | 3210/1302/2031 | 2031/1302/3210 | 3201/1032/2310 |
| 3210/2301/1032 | 3210/2031/1302 | 2031/3210/1302 | 3201/2310/1032 |

Translate $x_0=y_0=0$. The eight equations are $x_i+e y_i=x_j+e y_{\pi^{-1}(j)}$, first $j=s(i),e=1$, then $j=t(i),e=-1$, in index order. Row reduce in column order $x_1,x_2,x_3,y_1,y_2,y_3$, taking the first available nonzero pivot in each column. The minor gcd is the gcd of the absolute determinants of all square submatrices of order equal to the rank, taking row and column subsets in increasing order. Equivalently it is the product of the nonzero Smith invariant factors. The table can be obtained directly from the eight equations by expanding each such determinant along its first row. All displayed pivots and all nonzero invariant factors are units in $R$. Cases one and three have rank six and give only coincident points. In case two the equations reduce to $x_1=y_2-y_3,\ x_2=-y_3,\ x_3=y_2,\ y_1=y_2+y_3$. Subtracting the center $((y_2-y_3)/2,(y_2+y_3)/2)$ gives the claimed quarter-turn orbit. Reflections preserve this property. This proves the lemma over the specified composite rings as well.

Return to the three projections. Their centered $y$-coordinates are the same four distinct residues. For a fixed index $i$, its opposite vertex is fixed by the ordinate $-Y_i$. The other two ordinates are $b_i,-b_i$. By the square lemma the centered abscissa at $i$ can take only the two values $\pm b_i$. Across the three projections these abscissae are $X_i+a(-Z_i)$, with $X_i=x_i-\bar x$ and $Z_i=z_i-\bar z$. If $Z_i\ne0$ the three values are distinct because 2 is a unit. Thus all $Z_i=0$, contradicting the distinct layer heights. An addable point exists.

Adding it invokes the smaller-deficit result. For uniqueness, suppose a point lies in one full completion but is absent from another. All 13 lines through it are occupied in the latter by distinct points outside the original placement. This requires $h\ge13$. This finishes the proof.

**Corollary.** Every forbidden odd cube has deficit at least five. In particular $Q_3(25)\le620$ and $Q_3(49)\le2396$. Theorem 1 also holds vacuously on even cubes of side $n\ge4$. For $n\ge6$ planar slicing gives $h\ge n$ and at $n=4$ the maximum is four (Appendix A).

## 4. Higher-dimensional completion and an upper obstruction

**Theorem 2 (higher-dimensional completion).** For every odd $n\ge3$ and $d\ge3$, every placement with $0\le h\le H_d$ has a unique full completion. Set $H_3=4$, $H_4=14$, and for $d\ge5$ put $m=d-1$ and define
$$
 H_d=M_m+\min\left\{
 M_{m-2},\quad 3(H_{d-1}+1)-1-M_m,\quad
 \left\lfloor\frac{M_m-2^m-m-1}{m-1}\right\rfloor
 \right\}.
$$
The values of these lower guarantees for $d=3,\ldots,12$ are **4, 14, 44, 134, 404, 1,214, 3,644, 10,934, 32,689, 97,224**.

**Reduction of small-prime sides.** In the proof for $d\ge4$ all target deficits are at most $15\cdot3^{d-4}-1$, by the second term of the recurrence. For $3\mid n$, planar slicing gives deficit at least $2n^{d-2}$. For $5\mid n$, the full-size obstruction and Theorem 1 give at least $5n^{d-3}$ by cubic slicing. Both exceed the targets (use $n\ge3$ and $n\ge5$, respectively). Hence in the following argument 2, 3 and 5 are units. The use of the full-size obstruction here can be confined to dimension three.

**Lines avoiding a pencil.** In $R^m$, let $C$ be the union of the $M_m$ signed lines through zero. If $u\notin C$, it has two nonzero entries $a,b$ with $a\ne\pm b$. In three coordinates containing that pair there are at least two directions whose whole line through the projected $u$ misses the three-dimensional pencil. If the third entry is nonzero, there are at least two pairs of nonzero entries unequal up to sign. For each pair, vary the remaining coordinate along its axis. If the third entry is zero, write $u=(a,b,0)$. The axis of its third coordinate works. A point on its $(1,0,1)$-line belonging to the pencil would have $t,a+t\in\{0,\pm b\}$, forcing $a=\pm2b$ since $a\ne0,\pm b$. The $(0,1,1)$-line analogously requires $b=\pm2a$. Both equalities would force $3a=0$ or $5a=0$. This gives a second avoiding direction. Extending either of the two directions arbitrarily in the other $m-3$ coordinates, and including those directions with zero triple, gives at least
$$
 D_m=2\cdot3^{m-3}+M_{m-3}>M_{m-2}
$$
distinct avoiding directions (use $M_0=0$). Each avoids the full pencil by projection. No division by a coordinate of $u$ is used.

**Counting internally forced points.** Fix a coordinate hyperplane orientation, or a tilted one $x_i\pm x_j=c$. The latter is an intrinsic $m$-cube by eliminating one of the two coordinates. Its intrinsic signed directions are physical queen directions, and transverse physical directions have normal component a unit. In either orientation each slice has capacity $n^{d-2}$, and the deficits sum to $h$. Call a positive slice small if its deficit is at most $H_{d-1}$. Complete each small slice internally by induction. Let $L$ be the total number of points this proposes, with their slice identities retained. Every full extension must include them.

Suppose a proposed point $p$ is blocked in a transverse direction $v$. Project all proposed points along $v$ to its layer, with origin $p$. Section 2 shows that the projected missing labels $B_v$ meet every line of $C$ away from zero. In particular $h\ge M_m$. Write $h=M_m+s$. At most $b\le s$ labels lie outside $C$, and the extra labels on $C$ beyond the first on each line total $s-b$. If $s<D_m$, then
$$
                             L\le 1+s.
$$
For a proposed point projecting to $u\notin C$, all the avoiding lines through $u$ must meet $B_v$, by the plane count of Section 2 applied to each empty horizontal line of the proposed point. Since these lines meet only at $u$ and there are more than $b$, $u$ must itself be an exterior label. Some avoiding line through it contains no other exterior label. The corresponding plane has only one missing horizontal line, hence accommodates at most one proposed point projecting to $u$. Distinct proposals in different slices use different horizontal lines there, and a completed slice uses each line only once. This accounts for at most $b$ proposals outside $C$.

For a line $\ell$ of $C$, the plane over $\ell$ has exactly $|B_v\cap\ell|$ empty horizontal lines in its direction. The proposal $p$ already uses one. Other proposals projecting onto $\ell$ need distinct additional lines, by the same within-slice independence. Assign any other proposal at the center to one incident line to count it only once. Summing the extra capacities over $\ell$ gives at most $s-b$ other proposals on $C$. This proves the proposal bound.

**Finding an orientation.** Put $k=H_{d-1}+1$. If $h<3k$, each axis has at most two levels of deficit at least $k$, called heavy. In any axial view the missing lines form $h$ distinct labels with $m$ coordinate components. The count of labels at a given value of a retained coordinate is its slice deficit, by counting lines in that slice. If every orientation has $L\le l$, at most $ml$ labels use a nonheavy value in at least one component. The product of the heavy sets contains at most $2^m$ other labels. Thus
$$
                                h\le 2^m+ml.
$$

If $0<h<M_m$, a single positive small slice suffices by the pencil count. Such a slice exists. Otherwise, for $h<2k$ there is at most one positive level per axis and $h\le1$, which is itself small. For $2k\le h<M_m$, the heavy-box bound with $l=0$ gives $h\le2^m<2k$. Here $M_m<3k$ and $2^m<2k$ follow from $H_3=4$ or $H_{d-1}\ge M_{m-1}$, since for $m\ge3$, $2^m<3^{m-1}+1$.

For $h=M_m+s$ in the recurrence, $h<3k$, $s\le M_{m-2}<D_m$, and $h>2^m+m(s+1)$. Some coordinate orientation has $L>s+1$ by the heavy-box bound. By the proposal bound all its proposals are addable. This works also at $d=4,h=13$ where $k=5,m=3,s=0$. Nonnegativity of the terms in the minimum follows by induction from $3(M_{m-1}+1)-1-M_m=1$, and $M_m\ge 2^m+m+1$ for $m\ge4$ (start at four and use $M_{m+1}=3M_m+1$), so indeed $H_d\ge M_m$.

**The extra endpoint $d=4,h=14$.** Here $m=3,s=1,k=5$. Suppose every coordinate and every tilted pair orientation has at most two proposals, as the proposal bound would require in a placement with no addable point. Fix the view along the fourth axis. Its 14 distinct labels form a set in three coordinates. Equality holds in the heavy-box bound, since $14=2^3+3\cdot2$. Each of these three coordinates has two heavy values and exactly two occurrences outside them. The full eight-point heavy box occurs. Each of the other six labels has precisely one exceptional component.

For any pair of the three coordinates, each heavy pair combination occurs at least twice in the box. Translate their heavy pairs to $\{0,a\},\{0,b\}$. If $a\ne\pm b$, the four pair sums are distinct. At most two can be heavy, so the thin sum levels have total deficit at least four. Their deficits are precisely their counts in this axial view, because the fourth axis is horizontal to these tilted slices. This contradicts the assumed bound of two. Hence all three increments agree up to sign. Orient and translate the coordinates so each heavy set is $\{0,a\}$. For a coordinate pair, the sum levels $0,a,2a$ all occur at least twice and so do the difference levels $-a,0,a$. For either form at least one of these levels is nonheavy. It already spends the full allowance of two. The other two levels are heavy. There can be no further occupied level for that form.

Take an exceptional label having one component $c\notin\{0,a\}$. Compare it with another component, which equals 0 or $a$. The sum and difference requirements in either case give
$$
                  c\in\{0,a,2a\}\cap\{-a,0,a\}=\{0,a\},
$$
since $3a\ne0$. This contradiction supplies an orientation with at least three proposals and the proposal bound excludes any blocker there. It proves the extra endpoint. Adding a forced point and inducting down in $h$ proves existence and uniqueness throughout Theorem 2. The argument includes every odd composite side through the stated unit checks and the small-prime reduction.

For even $n\ge4$ and $d\ge4$ the deficit is at least $n^{d-2}\ge4^{d-2}>15\cdot3^{d-4}-1$. Theorem 2 therefore holds vacuously on these sides as well.

**Theorem 3 (Klarner-plane obstruction).** For $d\ge3$ and every prime $p>M_d$, there is an uncompletable placement of deficit $M_d-1$. Consequently $h^*(d,p)\le M_d-2$ along these primes.

Following Klarner [Klarner], take the full hyperplane $F$ with normal $(1,2,4,\ldots,2^{d-1})$ over $\mathbb F_p$. The highest weight with nonzero coefficient in a signed direction exceeds the sum of all lower weights. The dot product is therefore a nonzero integer of absolute value at most $2^d-1<M_d<p$. Each line has a unique intersection with $F$. For a point $q\notin F$, delete its $M=M_d$ blockers from $F$ and insert $q$. To reach full size with these survivors would require $M$ points outside $F$, including $q$. All deleted points attack $q$. Each outside point in a completion must have exactly the same set of $M$ blockers in $F$.

Use affine coordinates $(b,z)$ with $F=\{z=0\}$ and $q=(0,1)$. Write $A\subset F$ for the blockers of $q$. The blockers of $(b,z)$ are $b+zA$ by line intersection. The scalar-affine maps preserving $A$ form a group. They all fix its centroid as $p>M$, and for each nonzero scalar there is at most one such map. In coordinates centered at the centroid, they act by scalar multiplication. If the group has order at least $M$, the orbit of any noncentral member of $A$ has size at least $M$. It must be all of $A$, and lies on one affine line. But the $d$ blockers from the coordinate axes through $q$ are affinely independent because their displacements from $q$ are nonzero multiples of different basis vectors. This contradicts $d\ge3$. Hence fewer than $M$ outside points have the required blocker set. This rules out a full completion and proves Theorem 3.

**Sandwich corollary.** Theorems 1 and 2 give the initial interval through $H_d$ at every prime $p>M_d$. Theorem 3 exhibits a failing level $M_d-1$ there, so $M_{d-1}\le H_d\le h^*(d,p)\le M_d-2$.

**Forbidden slices.** For $3\le r\le d$, $n\ge3$, if a prime factor of $n$ is less than $2^r$, [HLS] excludes a full $r$-slice. Every such slice has deficit at least $H_r+1$ by Theorems 1 and 2. Summing over the $n^{d-r}$ slices gives
$$
Q_d(n)\le n^{d-1}-(H_r+1)n^{d-r}.
$$
For a forbidden four-dimensional board $Q_4(n)\le n^3-15$, in particular when the least prime factor is 11 or 13. For a forbidden five-dimensional board $Q_5(n)\le n^4-45$, in particular when the least prime factor lies between 17 and 31. Smaller forbidden slices may give a stronger bound on the same board.

## 5. Exact thresholds at 11, 13 and 17

**Theorem 4 (exact thresholds and completeness).** For $p=11,13,17$, $h^*(3,p)=11$. The full toroidal placements are the $264,624,2040$ valid affine planes, respectively. The minimum one-sided trade volumes are $110,156,272$. At each deficit from 12 through $K-4$ there is a placement with no completion. At each of the top four deficits $K-3$ through $K$ there is a placement with more than one completion.

We identify an affine placement with its graph $z=ax+by+c$. The slope test of Allison, Yee and McGaughey [AYM] requires $ai+bj-k\ne0$ for every signed direction $(i,j,k)$. This follows by testing differences in the kernel of $z-ax-by$. Over a field each line then meets the plane once. A planar layer is a permutation $q$ for which $q(y)$ and $q(y)\pm y$ each run through the field. Layers of gap $g$ attack across entries $(y,z),(y',z')$ exactly when both differences lie in $\{0,\pm g\}$.

**Finite layer lemma, sides 11 and 13.** Set $k=p-5$. If $k$ parallel coordinate layers of an independent set each contain at least $p-1$ queens, their internal completions lie in a single valid affine plane.

| $p$ | Planar permutations | $k$ | Normalized feasible collections | Nonaffine collections | Valid slopes |
|---:|---:|---:|---:|---:|---:|
| 11 | 88 | 6 | 6,048 | 0 | 24 |
| 13 | 4,524 | 8 | 38,016 | 0 | 48 |

**Enumeration proof.** Generate permutations by visiting rows in order and taking every $z$ with $z,z-y,z+y$ unused in their respective columns. Choose one layer as $x=0$ and translate its completed value at $y=0$ to zero. Enumerate increasing lists of $k-1$ further nonzero positions and their permutations. For each pair reject patterns whose cross-layer attack edges cannot be covered by one deletion per layer. A precomputed gap-one relation suffices for this filter since common dilation maps gap one to each nonzero gap. Translating any first deletion to $(0,0)$ is valid, and a full layer can be punctured for this test. On each surviving collection test the union of **all** its cross-layer edges. Choose any uncovered edge, branch on deleting either endpoint, forbid a second distinct deletion in a layer, and accept when all edges are covered. Every feasible puncturing occurs in a branch and every accepted leaf realizes the collection. Recover $a,b,c$ from two completed layers and test every entry and the signed-direction slope criterion. The terminal counts are given in the table. As a check the affine count equals the number of valid slopes times $\binom{p-1}{k-1}$. A second enumeration starts from punctured layers and enumerates actual placements by forbidding individual cells.

**Finite layer lemma, side 17.** Six mutually compatible full parallel layers at six distinct positions have affine layer permutations.

**Enumeration proof.** Normalize a hypothetical nonlinear layer to $x=0$, with its permutation $q$ satisfying $q(0)=0$. Generate it row by row, taking every $z\in\mathbb F_{17}$ with $z,z-y,z+y$ unused in the respective columns. There are 8,276 normalized permutations, of which 8,262 are nonlinear. Normalize the nonlinear anchor further by a common nonzero dilation of the three coordinates, independent sign reversal of $z$, shifts to any point of the anchor as origin, and interchange of $y,z$. These operations preserve the cube and the set of all possible layer gaps. They give 22 anchor classes.

For each class and every $g=1,\ldots,16$, generate all full partners at $x=g$ by the same permutation recursion, additionally forbidding in row $y$ every entry $q(y+ig)+jg$, $i,j\in\{-1,0,1\}$. These are exactly the nine possible transverse attacks from the anchor. Select a partner in increasing order of layer position, filter all remaining domains by the same rule at the new gap, and count paths to five selected partners. The count is zero. The independent Python enumeration first builds a flat table of all 140,692 full planar permutations. It filters it separately at each gap, builds the graph of compatible candidate partners by comparing physical coordinate differences, and counts five-cliques. It also gets zero for all 22 representatives. Both implementations cover all six-position choices containing the distinguished nonlinear anchor. An additional enumeration through all 8,262 normalized nonlinear anchors, without the 22-class reduction, found no such collection. The 14 linear anchors give 6,782,208 compatible five-partner sets as a positive control.

**Blocker lemma.** On each of these three sides, two distinct compatible outsiders of a valid plane have at most four common blockers. At side 17, for every six-element $X\subset\mathbb F_{17}$ one also has $\sum_{t\ne0}A_t(X)^2\le18$, with $A_t$ defined below.

Translate to $F=\{z=ax+by\}$. For $q=(x,y,ax+by+t)$ outside $F$ the 13 blockers have horizontal offsets $t(i,j)/e$, where $e=ai+bj-k$. The abscissae of an outsider at height $t$ must avoid $X-tT_x$ if all levels of $X$ are full in $F$, where $T_x=\{i/e\}$. Thus there are at most $A_t(X)=17-|X-tT_x|$ choices. Define $B_t(Y)$ similarly for ordinates. If $X\subseteq X'$, then $A_t(X')\le A_t(X)$ by inclusion of the forbidden sets. In particular a six-level estimate applies when more than six levels are full.

For the finite computation take every $(a,b)$ passing the slope test. Set $U=\{(i,j)/e\}$. Translation in $F$ and common dilation normalize the first outsider to $(0,0,1)$. For each nonzero $t$ count the occurrences of each $(x,y)$ in the ordered differences $u-tv$ with $u,v\in U$. This is the intersection multiplicity with the blockers of $(x,y,ax+by+t)$. Discard the identical point and the points attacking $(0,0,1)$. The maximum is four at each side. At 17 enumerate the 120 slopes, all $\binom{17}6=12,376$ choices of $X$ and all 16 nonzero $t$ in the formula above. The maximum squared sum is 18, also for $Y$ by exchanging coordinates. Physical line-intersection enumerations give the same maxima.

**Deduction for 11 and 13.** At $h\le11$ at most five parallel layers have two or more holes. The dense $x$-layers determine one valid plane $F_x$ by the first finite lemma. When there are more than $k$, exchange one member of a $k$-subset at a time. Two common completed layers determine the plane and the exchanges connect all subsets. Likewise obtain $F_y$. At least $k(k-1)>p$ queens occur at intersections of dense layers in the two orientations, because a dense $x$-layer misses at most one $y$-value. Distinct planes meet in at most $p$ points, so $F_x=F_y=F$. Outsiders must lie in one of at most five sparse levels in each coordinate $x,y$. Their $(x,y)$ labels are distinct, hence $s=|S\setminus F|\le25$.

**Deduction for 17.** At $h\le11$ there are at least six full slices in **each** coordinate orientation. Every full $x$-layer is affine by the finite fact, since it can be included in a set of six. Any two full $x$-layers have the same slope in the $(y,z)$-plane because different slopes meet at some common $(y,z)$, violating the $x$-axis condition. The full $y$-layers similarly share a slope in $(x,z)$. Write these slopes as $b,a$, respectively. At every intersection of their full layers, comparing the two intercepts forces $z=ax+by+c$ with one common $c$ across the union of all such layers. Explicitly, if the two intercept functions are $f(x),g(y)$, then $f(x)-ax=g(y)-by$ on a nonempty Cartesian product.

To verify that $F$ is valid, observe that all directions with zero $x$-component are safe in a full $x$-layer. If a transverse queen direction lay in $F$, following it from a queen of one full $x$-layer to a second full $x$-layer would give an attack. Thus every queen line intersects $F$ in one point. In particular a point outside $F$ has 13 distinct blockers on $F$.

At height $t$, at most $A_t(X)B_t(Y)$ outsiders are possible, since $(x,y,t)$ determines the point. Taking full level sets and using monotonicity, Cauchy–Schwarz and the blocker lemma give $s\le18$.

**Conclusion at all three primes.** If $s>0$, let $W$ be the union of the $s$ blocker sets and $m_u$ their multiplicities. Then $\sum m_u=13s$ and $\sum m_u^2\le13s+4s(s-1)$. Hence
$$
|W|\ge\frac{169s}{4s+9}\ge s+12\qquad(1\le s\le25),
$$
where the second inequality is $4(s-1)(27-s)\ge0$ after clearing the denominator. All of $W$ is absent from $S$, forcing $h\ge|W|-s\ge12$. Thus $S\subseteq F$. At $h=0$ this classifies every full board, and $|S|>p$ gives uniqueness since two distinct planes meet in at most $p$ points. The counts are $p$ times $24,48,120$ respectively. At 17 this proves completeness of Pearson and Pearson's linear count [PP], recorded in [Kunt, Table 7]. Two nonparallel valid planes intersect in $p$ points and there are several valid slopes. The minimum one-sided trade therefore has size $p^2-p$.

For the first obstruction choose any valid plane, remove the 13 blockers of an outsider $q$, and insert $q$. Every removed point attacks $q$. Any further compatible outsider has at most four blockers among the removed points, hence attacks a survivor. The resulting placements of sizes 109, 157 and 277 are maximal. More than $p$ survivors remain, so three of them are noncollinear. Together with $q$ they span affine three-space and lie in no full placement. Retain these four and any number of other survivors to witness **non-existence** at every deficit $12,\ldots,K-4$. Subsets of sizes zero through three of the common line of two nonparallel valid planes witness **ambiguity** at deficits $K-3,\ldots,K$. This proves Theorem 4.

## 6. Quantitative residue-shadow bounds

**Theorem 5.** Let $p<2^d$ be prime, $n=pm$, and $r$ the least nonnegative residue of $m^{d-1}$ modulo $p$. Every placement satisfies
$$
h^2+(1-2r/p)h\ge p^{d-2}r(p-r).
$$
In a cube, $5\parallel n$ forces $h\ge5$ and $7\parallel n$ forces $h\ge7$. In particular $Q_3(35)\le1215$.

**Proof.** Let $F$ count the queens in the $N=p^d$ residue cells. Each residue line has $m^{d-1}$ physical lines above it, by dividing its $pm^d$ physical points by $pm$. In each direction the residue-line counts equal $m^{d-1}$ minus nonnegative deficits summing to $h$. For every nonzero frequency $\xi$ on $\mathbb F_p^d$, two of the $2^d$ binary vertices have the same dot product with $\xi$. Their difference gives a signed direction perpendicular to $\xi$. The character is constant on its lines, and the sum of these constants over the parallel class is zero. Thus the unnormalized Fourier coefficient $\widehat F(\xi)$ is a sum of deficit terms of total absolute weight at most $h$. This is the shadow used by Williams [Williams4].

Put $L=K-h$ and $s=L\bmod N$ with $0\le s<N$. Among integers of fixed sum, the sum of squares is minimized by values differing by at most one, by moving one unit from a larger to a smaller entry. Parseval gives
$$
s(N-s)\le N\sum_x F(x)^2-L^2
=\sum_{\xi\ne0}|\widehat F(\xi)|^2\le(N-1)h^2.
$$
Write $R_0=rp^{d-1}$. If $h\le R_0$ substitute $s=R_0-h$. Otherwise $(R_0-h)(N-R_0+h)\le0$. In both cases expansion gives the claimed bound. For $p=5$, the nonzero squares $1,4$ both force $h\ge5$. For $p=7$, the residues $1,2,4$ force $h\ge7,9,10$, respectively. At side 35 the last case applies and $35^2-10=1215$. For $p^2\mid n$ one has $r=0$ when $d\ge2$. The constant integral shadow $m^{d-1}/p$ shows why this relaxation alone does not detect the obstruction there.

## 7. Formal verification and finite certificates

The Lean 4 development contains 120 public theorems in 30 modules, with zero occurrences of `sorry` and zero custom axiom declarations. Its axiom audit allows only propositional extensionality, classical choice and quotient soundness. Formalized results include the planar lemma, odd-order pencil arguments, the four-hole theorem, the Klarner obstruction, completion through $M_{d-1}$ for $d\ge4$ and the cubic residue-shadow consequences. The surplus $H_d-M_{d-1}$, including the 14-hole endpoint, rests on Section 4's proof. The exact thresholds in Section 5 use independent finite enumerations.

| Certified exclusion | Cases | LRAT lines |
|---|---:|---:|
| Size 20 at side 7 | 11 | 456,883 |
| Size 29 at side 8 | 14 | 1,769,344 |
| Size 53 at side 10 | 420 | 9,448,657 |
| 22 slope-two quotient orbits | 16 | 1,486,681 |
| 22 orbits in seven other direct quotients | 182 | 8,902,326 |
| Total | 643 | 22,063,891 |

CaDiCaL 3.1.0 returned UNSAT for each instance. An independent LRAT checker [LRAT] derives the empty clause in every case. Geometric regeneration verifies the input CNF hashes separately. The manifest identifies all compressed and decompressed inputs and proofs by SHA-256. Appendices A and C give the covering arguments connecting the formulas to the boards. Two rounds of independent computational and proof audits checked the finite deductions, including composite-ring instances of the square lemma and the six-layer lemma with no nonlinear-anchor symmetry reduction. The accompanying verification ledger identifies each calculation and its replay command.

## 8. Open problems

Is $h^*(3,p)=11$ at every prime $p\ge11$? For primes $p>M_d$, can the lower bound be increased to $(1-o(1))M_d$ as $d$ grows, uniformly in $p$? Even the next case of the odd-cube theorem, five holes, remains open. The side-three singleton has deficit eight and no extension, so the sharp guarantee uniform over odd cubes lies between four and seven.

Williams's Conjecture 5 asks for a deficit at least $c n^{d-2}$ on every forbidden board with an absolute $c>0$. In particular, do the true deficits tend to infinity on cubes of side divisible by five or seven and coprime to six? At side 25 the unrestricted interval is $525\le Q_3(25)\le620$. The symmetry bounds in Appendix C specify which constructions could improve its lower endpoint.

## Appendix A. Exact small boards

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $Q_3(n)$ | 1 | 1 | 4 | 7 | 8 | 19 | 28 | 27 | 52 |
| $h^*(3,n)$ | 2 | 7 | 11 | 17 | 27 | 29 | 35 | 53 | 47 |

The lower bounds are given by coordinate lists in the artifact. Two points attack precisely when the nonzero circular lengths of their coordinate differences all coincide. This makes the sides two and three cliques. At four, equal parity vectors give only lengths zero and two, and complementary parity vectors give only lengths one. The four complementary pairs of parity classes are cliques. At six and nine partition into respectively eight and 27 translates of a scaled side-three board.

At five, translate one queen to zero and enumerate all independent subsets of its compatible neighbors, in lexicographic order. For a current set and its eligible suffix, visit each point in order and recurse on the later points compatible with it. Every rooted independent set occurs once. There are 5,712 rooted seven-sets, none extendible to eight, and no larger set by deletion. Translations give $5712\cdot125/7=102000$ labeled seven-sets. The package checker reruns this count.

At seven a set of size 20 has a largest planar layer of size at least three. Generate all layers, identify translates, signed coordinate exchanges and common dilations, fix the largest layer and cap each other layer at that size. Eleven cases exhaust the possible first layers. At eight reduce each point modulo four and identify $r$ with $r+(2,2,2)$. The resulting 32 classes are cliques, since displacements within one class have nonzero lengths all four or all two. A 29-set misses three classes. Their triples fall into 14 translation and signed-permutation orbits. A translation preserving each class normalizes the first queen of a designated occupied class.

At ten, eight parity classes are scaled copies of side five. For a 53-set at least five classes are full. Translate one to class zero and enumerate its 12 seven-point shapes up to board symmetry. Choose four other full classes in $\binom74=35$ ways. Branch on compatible choices of their seven-sets, testing the actual modulo-ten displacements, and require 18 further compatible queens in the remaining classes. Every 53-set occurs in some branch. The 420 certified inputs encode these cases, with 49,414 residual branches in total. In all three boards the residual constraints enforce at most one point per queen line (equivalently all pair conflicts) and the necessary cardinality. Section 7 certifies the three exclusions. Any larger set could be reduced to the excluded size.

For higher-dimensional boards of side five the attack graph contains the strong product $C_5^{\boxtimes d}$, since a nonzero difference with coordinates in $\{0,\pm1\}$ attacks. Lovász proved $\vartheta(C_5)=\sqrt5$ [Lovasz]. Multiplicativity on strong products gives $Q_d(5)\le 5^{d/2}$. Two copies of the code $(t,2t)$ in disjoint coordinate pairs give 25 independent points in dimension four. The bundled 41-point code in dimension five passes all 121 projections. Consequently $Q_4(5)=25$ and $41\le Q_5(5)\le55$.

Williams's 2025 Cambridge thesis [Thesis] was inspected, including Chapter 6. It contains neither a table of small $Q_3(n)$ nor completion results. The full text of Bell and Stevens [BS] remains to be checked through a library before journal submission. The literature search and OEIS comparisons are recorded in the prior-work ledger.

## Appendix B. Lifting compatible line data

For each direction $v$, choose a **set** $B_v$ of $h$ affine $v$-lines. For each pair $v,w$, their multisets of images in $G/\langle v,w\rangle$ must agree. For actual placements this follows because the two line families have equally many occupied and equally many total lines in each coset. A lift is a set of $h$ points whose line projections are exactly the specified sets. At odd sides a lift, if it exists, is unique for $h<M_d$, since an atom absent from a second lift would require a distinct second atom on each of its $M_d$ lines.

**Theorem B.1 (abstract lifting).** On every cube of prime side $p\ge5$, every pairwise-compatible simple family of mass $h\le3$ lifts uniquely. At mass four the assertion fails already at $p=5$. The hypothesis concerns only line data.

For $j=1,2,3$ and $\alpha\cdot v=0$, each view defines the homogeneous polynomial
$$
f_{v,j}(\alpha)=\sum_{L\in B_v}(\alpha\cdot x_L)^j,
$$
where $x_L$ is any point of $L$. Compatibility gives agreement on every intersection of two dual planes $v^\perp,w^\perp$, since the linear form there is constant on cosets of $\langle v,w\rangle$.

These polynomials are restrictions of a single homogeneous polynomial $F_j$ on the three-dimensional dual space. To see this, projectivize the dual planes to 13 lines. In the following order the numbers of distinct points at which each new line meets the preceding union are $0,1,2,3,4,4,4,4,4,4,5,6,6$. In order, the normals are

$$
\begin{gathered}
(0,0,1),\ (0,1,-1),\ (1,-1,-1),\ (1,0,-1),\ (1,1,0),\\
(1,-1,1),\ (0,1,0),\ (0,1,1),\ (1,-1,0),\\
(1,0,0),\ (1,0,1),\ (1,1,-1),\ (1,1,1).
\end{gathered}
$$

The coincidence test for two intersections on a new line is the vanishing of a three-by-three determinant of these normals. Its truth is the same over every $\mathbb F_p$, $p\ge5$, as over the rationals. Every such integer determinant has absolute value at most four. Indeed the maximum on $[-1,1]^9$ occurs at a sign matrix by separate linearity, where the determinant is divisible by four and has absolute value at most $3^{3/2}<8$. The intersection counts are also independently checked by listing projective points.

Extend the polynomial from the first line arbitrarily to the ambient space. For each of the next three lines, its intersections with previous lines are distinct. The discrepancy on the new line vanishes at all these points. If their number exceeds $j$ the discrepancy is zero. Otherwise it is divisible on that line by the product of the previous line equations. Extend the quotient arbitrarily to a homogeneous ambient polynomial and add its product with the old equations to the ambient interpolation. This corrects the new line and preserves the old ones. On all subsequent lines agreement at four distinct points already forces equality in degree at most three. This proves the assertion about $F_j$.

As in Section 3, some coordinate $z$ has a singleton positive slice when $1\le h\le3$. For abstract data, the distribution of this coordinate is read from any horizontal view containing $z$ as a label component. Pairwise compatibility makes it the same in those views. If all coordinate distributions were concentrated then every axis view would have only one possible label. For mass greater than one this contradicts simplicity. A nonconcentrated distribution of mass at most three has a singleton.

Write $a$ for its singleton value and $P(Z)$ for the polynomial which is one at $a$ and zero at the other occupied levels. Lagrange interpolation gives degree at most two. For each horizontal form $r=X,Y,X+Y,X-Y$, the horizontal line view annihilating $r$ reports the pairs $(r,z)$. The singleton's reported $r$ value equals $\sum rP(z)$ in that view. These four reported values respect linearity in $r$. Indeed, for $j=0,1,2$, the coefficient of $t$ in $F_{j+1}(Z+tr)$ is $(j+1)\sum r z^j$ in the corresponding view. The coefficient is a directional derivative, linear as a function of $r$, and $j+1$ is invertible. Taking the linear combination specified by $P$ proves the claim.

Consequently the singleton lines in all four horizontal views concur at $(x,y,a)$, with diagonal labels $x+y$ and $x-y$. In every transverse view the same four-line argument as in Section 2, now using only pairwise compatibility, forces the label of this point. Remove the point's label from each view. The remaining family is simple and compatible. Induction on the mass gives a lift, and the $h<M_3$ argument gives uniqueness.

The guarantee is sharp at $p=5$. Mass four for primes $p\ge7$ remains open. Here are explicit nonlifting families of masses four and five at side five. For a direction with first nonzero component in position $k$, set $x_k=0$ and read the remaining two coordinates in order. An entry $ab$ encodes the representative with these digits. Pairwise compatibility can be checked by sorting the dot products with $v\times w$ in each pair of views, and nonlifting by testing the $125$ points for membership in all views.

| Direction | Mass four | Mass five |
|---|---|---|
| $0,0,1$ | 00, 13, 24, 30 | 03, 13, 20, 34, 42 |
| $0,1,-1$ | 04, 14, 22, 30 | 02, 14, 23, 34, 44 |
| $0,1,0$ | 00, 13, 21, 34 | 00, 12, 24, 31, 43 |
| $0,1,1$ | 04, 13, 24, 30 | 01, 13, 23, 31, 40 |
| $1,-1,-1$ | 04, 10, 33, 42 | 11, 20, 23, 34, 42 |
| $1,-1,0$ | 04, 13, 30, 41 | 12, 20, 23, 34, 41 |
| $1,-1,1$ | 04, 11, 32, 40 | 13, 21, 22, 34, 40 |
| $1,0,-1$ | 03, 04, 32, 40 | 00, 21, 32, 34, 43 |
| $1,0,0$ | 00, 04, 31, 43 | 03, 22, 31, 34, 40 |
| $1,0,1$ | 02, 04, 30, 41 | 01, 23, 30, 34, 42 |
| $1,1,-1$ | 04, 20, 22, 23 | 13, 22, 30, 31, 34 |
| $1,1,0$ | 04, 20, 21, 23 | 10, 21, 32, 33, 34 |
| $1,1,1$ | 04, 20, 21, 22 | 12, 20, 31, 33, 34 |

Embed the side-five points in side $5m$ by coordinatewise multiplication by $m$. Represent each selected line by its scaled representative and take the entire line of the original signed direction on the larger board. Each line meets the embedded subgroup in exactly its original five scaled points, by the unit pivot. Distinct labels remain distinct. A pairwise matching of small-board lines within cosets of a two-direction span maps to a matching within the corresponding large-board cosets. The three axis views force any common candidate into the embedded subgroup, where the original example has none. This proves nonlifting at masses four and five for every multiple of five, including odd composites. A purely pairwise gluing theorem at mass four therefore cannot lower the order-25 upper bound further without additional information about the placement.

In the mass-four example the $x=0$ singleton has horizontal reports $y=z=0$ but $y+z=4$. Scaling gives $4m$ at side $5m$. For odd sides this violates the sum identity for an actual singleton slice. The abstract compatibility problem thus has different hypotheses from Theorem 1.

## Appendix C. Periodic ceilings and constructions at side 25

**Order-25 periods.** The maximum among placements invariant under a translation of order 25 is 525. For period $(0,1,2)$ use the orbit coordinates $(x,b)=(x,z-2y)$. A collection of orbits is independent exactly when $x$ and each of the seven forms $b-sx$, $-3\le s\le3$, are separately injective. Indeed a transverse attack has $\Delta y,\Delta z\in\{0,\pm\Delta x\}$, realizing precisely the seven slopes. At a common $x$, different intercepts give a conflict along the $z$-axis by taking the same $y$. Each orbit internally is a full planar solution. For a construction take these $(x,b)$ pairs and let $y$ range over the full ring.
$$
\begin{gathered}
(1,10),(2,16),(3,22),(5,11),(6,1),(7,19),(8,15),\\
(9,8),(10,23),(11,3),(12,12),(14,7),(15,0),(17,20),\\
(18,4),(19,9),(20,24),(21,17),(22,13),(23,6),(24,21).
\end{gathered}
$$
The eight tests on these 21 pairs verify the lower bound. Here and below a low digit is a residue modulo five. For the upper bound, equal low digits of $x,b$ force an attack, since the seven slopes cover $\mathbb F_5$ (use the vertical direction when $\Delta x=0$). A 22-orbit placement thus misses three low cells. Translations, common unit dilations and reflection of $b$ reduce the missing triples to 16 cases. Translations by multiples of five normalize one occupied choice. Require one point from each remaining cell and exclude conflicting pairs. The first quotient exclusion in Section 7 proves infeasibility.

In general reduce a primitive period modulo five. If the nonzero coordinates have just one circular length then five times the period attacks. Conversely, having both lengths prevents attacks for unit steps by reduction, and for nonzero multiples of five by dividing the step by five. Generate all primitive triples, keep the admissible ones and take the least representative under signs, coordinate permutations and multiplication by units. There are 23 classes. Quotient along a unit pivot, project all physical attack differences, and use the resulting difference graph on $(\mathbb Z/25)^2$. Each low cell again holds at most one orbit, since two would give ten points in one scaled copy of the side-five cube. For 16 classes there is an invertible two-by-two matrix taking every nonzero multiple of the eight slope-two quotient directions into the forbidden set. These contain a copy of the solved graph on all vertices. For each of the seven remaining quotients the three missing cells have 26 cases under translations and common unit dilation. All 182 cases exclude 22 orbits by Section 7. The reduction generator verifies invertibility and all required difference inclusions.

**Variable-slope layers.** Even a union of whole layers $(x,y,a_x y+b_x)$ with arbitrarily varying slopes cannot exceed 525. Independence within a layer forces $a_x\equiv\pm2\pmod5$. If two slopes differ modulo five, their difference is a unit modulo 25, so the graphs intersect at a common $(y,z)$ in their two layers. All slopes thus agree modulo five. Suppose slopes differ modulo 25 between layers separated by $u$. When $5\nmid u$, the allowed offsets $(e_z-a_{x'}e_y)u$ with $e_y,e_z\in\{-1,0,1\}$ cover every residue modulo five. Choose the offsets to match the intercept difference modulo five. The resulting equation for $y$ has coefficient $a_{x'}-a_x$ of gcd five with 25, so it has a solution, giving a cross-layer attack. Thus layers in different $x$ residue classes must have identical slope modulo 25. If at least two residue classes occur, every slope is identical and the order-25 ceiling applies. Otherwise there are at most five layers.

**Five-hole propagation.** At $h=5$ a coordinate singleton always exists, since otherwise, every coordinate has at most two deficient levels and an axial view has room for at most four labels. At a blocked forced point of such a slice, at most one of its four horizontal rays can have a second missing label. Blocked status therefore propagates to all slopes joined along the other three horizontal directions. In fact at least **eight of the nine** slopes must be blocked. For $h=6$ the same test requires at least four at a blocked singleton. Here is a small explicit enumeration for these necessary conditions. For every nonempty subset $D$ of the nine grid slopes and each $u\in D$, form the set of horizontal direction classes of $v-u$ over $v\notin D$, keeping only differences parallel to an axis or diagonal. Retain $D$ if these class counts are all at most $h-4$. At surplus one the survivors have sizes 8 (nine subsets) and 9 (one). At surplus two the smallest survivor has size 4 (one subset). This uses only integer grid adjacencies, valid also modulo every odd $n\ge5$. The single-extra-label case no longer supplies the disjoint four-point trade.

**Order-five periods.** Write a candidate translation as $5t$ with $t\in\mathbb F_5^3\setminus\{0\}$. Its orbit has an internal attack exactly when its nonzero coordinates have a single circular length, since the only nonzero steps on the orbit are scalar multiples modulo five. For a nonempty periodic placement both lengths 1 and 2 must occur. Modulo choice of generator, signed coordinate permutations give two classes. With a zero coordinate the representative is $(0,1,2)$. There are 3 choices for the zero coordinate and 2 slope choices, giving 6 subgroups. Without a zero coordinate the repeated length can be normalized to 1, giving $(1,1,2)$ and the other 12 admissible subgroups. Equivalently, among the 31 projective points the 13 queen directions are excluded. Each admissible subgroup partitions the board into 3,125 orbits of five. Each low-digit coset contains at most one selected orbit since two would exceed $Q_3(5)=7$.

**Proposition.** An order-five-periodic placement at side 25 has at most **615** points (123 orbits). Both period classes attain at least 525.

By Theorem 1 an improvement over 615 would have to have size 620, since a periodic size is divisible by five. At deficit five there is a coordinate singleton by the axial label count. Call its normal coordinate $z$. Necessarily $t_z\ne0$ modulo five, since an invariant layer is a union of five-orbits and cannot have size 24. Its unique internal completion point $p$ cannot be addable, since adding it would give deficit four and complete this forbidden cube. At least eight transverse directions must therefore be blocked by the preceding propagation count.

In direction $v=(a,b,1)$ the five projected missing lines form a single orbit under the projected translation. Indeed $5t$ cannot fix an individual queen line, by the period admissibility test. In the slice this orbit has order-five direction
$$
                       (t_x-a t_z,\ t_y-b t_z)\pmod5.
$$
If this is a scalar multiple of any signed horizontal direction $w$, all five projected labels lie on a single physical $w$-line. To meet the $w$-line through $p$ it must be that line. To meet any other horizontal line through $p$ it must then contain $p$. Such a $v$ cannot be blocked. The only remaining projective slopes in $\mathbb F_5^2$ are $\pm2$. In the $3\times3$ choices of $(a,b)$, each of these two slope equations has at most three solutions, since $t_z\ne0$. This gives at most six blockable directions. To obtain the sharper bound, enumerate nonzero triples $t$ with both lengths and $t_z\ne0$ and count the nine pairs for which $t_x-at_z\ne0$ and $t_y-bt_z=\pm2(t_x-at_z)$ in $\mathbb F_5$. The maximum is four. Either bound contradicts the required eight. Thus 124 orbits are excluded.

**Search at side 25.** Searches within the two order-five period classes attained 105 orbits (525 points) in each. Each 525-point example regained an order-25 symmetry. Holding a six- or seven-point low residue cell fixed gave aperiodic examples of sizes 508 and 498. Fixing three such cells gave 411 and 396 points. An exchange search starting from a split intercept construction returned to 525. The two aperiodic examples and the second periodic example have translation stabilizer orders $1,1,25$, respectively.

There were 48 orbit and 16 physical destruction-and-repair neighborhoods around 525-point incumbents. In **51 of 64** cases the compatible candidate count equals the number freed, so rigidity follows by counting (36 orbit cases and 15 physical cases). The other **13** are nontrivial solver certificates for the specified fixed cores, with one to 25 extra candidates. Kissat and an independently encoded CaDiCaL run returned UNSAT on each. These local exclusions are separate from the 643 archived LRAT cases. A further 96 physical mixed-integer repairs preserved the three best sizes. In 4,250 tested unions of two 525-sets, a perfect matching of identical or conflicting pairs certifies a maximum of 525 inside that union. These experiments leave the unrestricted maximum open.

## Appendix D. Limits of incidence and two-point relaxations

**Signed incidence theorem.** Let $p=5$ or $7$, $m>1$, $\gcd(m,210)=1$, $n=pm$, and $r=m^2\bmod p$. For every nonattacking $T\subset\mathbb F_p^3$ there is an explicit integer function $X$ on $\mathbb Z_n^3$ with every line sum in $\{0,1\}$ and exactly
$$
 h=r(p^2-|T|)
$$
zero lines in each direction. Its mod-$p$ shadow is the nonnegative array $(m^2-r)/p+r1_T$. In particular this is an $O_p(1)$ witness even at the full modulus. The array can have large negative entries. With nonnegative integer entries, the same line conditions would force a genuine placement.

**Construction.** Use CRT coordinates $(a,z)\in P\times Z$, where $P=\mathbb F_p^3$ and $Z=\mathbb Z_m^3$. A line is a product of its two factor lines because the step parameter ranges independently in the two factors. For a product function its line sum factors accordingly. Let $C=\{z:z_1+2z_2+4z_3=0\bmod m\}$. Every direction meets $C$ exactly once per line by the binary-weight unit test. Delete $r$ distinct centers $z_1^*,\ldots,z_r^*$ in $C$ and write $b=1_{C\setminus\{z_i^*\}}$. Its mass is $m^2-r$, divisible by $p$. The $m$-line sums of $b$ are 0 on lines through the centers and 1 elsewhere, with different centers giving distinct lines in each direction.

For a physical line with $m$-component $L$, prescribe background sum $\sum_{u\in L}b(u)$. The rational array $A(a,z)=b(z)/p$ has these sums. For the other, set $b_0=b$ and let $b_k$ average $b$ over its first $k$ coordinates, $1\le k\le3$. For each $k$ let $i<j$ be the complementary coordinates and $D_k(a)=1_{\{a_i+2a_j=0\bmod p\}}$. Its $p$-line sum is one in every direction except the axis $e_k$, since a nonzero signed sum on these two coordinates has absolute value at most three. Define
$$
 B(a,z)=b_3/p+\sum_{k=1}^3 D_k(a)(b_{k-1}-b_k)(z).
$$
Each product term has the $m$-line sum of $b_{k-1}-b_k$ in every direction. Along the exceptional axis both the required sum and the product sum vanish by the averaging definition. The constant term contributes $m b_3$, so telescoping verifies the background line sums. Now $pA$ and $m^3B$ are integral because the averages have denominators dividing $m^3$ and the constant term satisfies $m^3 b_3/p=(m^2-r)/p$. Take any integer $c$ with $cm^3\equiv1\bmod p$. Then
$$
 (1-cm^3)A+cm^3B
$$
is integer-valued and retains the background line sums. At each center $z_i^*$ add $1_T(a)$. This gives $X$.

For each direction the missing labels are precisely the product of the $p^2-|T|$ unused labels of $T$ with the $r$ distinct center labels modulo $m$. These physical labels are all simple. Summing over $z$ annihilates every difference $b_{k-1}-b_k$, giving the stated shadow. Every linear incidence congruence valid for integer weights holds, including integrality of every translate of the Halberstam–Lee–Schildkraut convolution with an integral kernel [HLS]. This rules out deriving any uniform diverging deficit on these families solely from integer point weights, binary line occupancies and the incidence equations. Two-point or nonlinear tests involving individual cell values can impose additional conditions.

For $p=5$ use
$$
 T=\{(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)\},
$$
for $p=7$ use $T=\{(t,2t,0):t\in\mathbb F_7\}$. The infinite choices $m=11^j$ for $p=5$ and $m=13^j$ for $p=7$, $j\ge1$, both give $r=1$. The deficits 18 and 42 here require $m^2\equiv1\pmod5$ and $m^2\equiv1\pmod7$, respectively, with $\gcd(m,210)=1$. Other sample residues give 72 at $r=4,p=5$ and 84 at $r=2,p=7$. The general formula also gives 168 at $r=4,p=7$. The table uses the lexicographically first centers and $0\le c<p$.

| $n$ | $p,m$ | Empty lines per direction | Min and max cell weight | Physical lines individually checked |
|---:|---:|---:|---:|---:|
| 55 | 5, 11 | 18 | $-252,\ 979$ | 39,325 |
| 65 | 5, 13 | 72 | $-1246,\ 4904$ | 54,925 |
| 77 | 7, 11 | 84 | $-182,\ 1048$ | 77,077 |
| 91 | 7, 13 | 42 | $-1811,\ 10507$ | 107,653 |

**Composite-group theta bounds.** Let $G=(\mathbb Z/n)^3$ and let $D$ consist of the nonzero attack differences. Translation averaging in the theta semidefinite program makes the matrix $X_{xy}=a(y-x)/|G|$ for an even real kernel $a$. The Fourier characters diagonalize this matrix. Thus maximize $\sum a$ subject to $a(0)=1$, $a|_D=0$, $\widehat a\ge0$. Adding $a\ge0$ gives the nonnegative Delsarte bound $\vartheta^-$. Normalized difference counts of any independent set are feasible and have objective equal to its size. Both optima are respectively 80, 125 and 625 for $n=10,15,25$.

For reproducible exact certificates, average further by coordinate signs, permutations and common unit dilations. Index safe nonzero orbits by $j$, with sizes $w_j$, and frequency orbits by $i$. Let $A_{ij}$ be the sum of character $i$ over orbit $j$. The resulting program is $1+\max w^Tx$ subject to $Ax\ge-\mathbf1$, with $x$ free for theta and nonnegative for the strengthened version. A nonnegative dual $y$ with $-A^Ty=w$ (or $\ge w$ for nonnegative $x$) gives the upper bound $1+\mathbf1^Ty$. The supplied rational primal and dual vectors attain equal objectives for both versions at each side. To check the entries of $A$, count exponents of the character on its orbit and reduce the resulting integer polynomial modulo the cyclotomic polynomial $\Phi_n$. Unit invariance makes every remainder constant.

Set every physical point variable to $1/25$. Every queen line sums to one and each of the 125 low-digit cosets has total five, below its capacity seven. The objective is 625, also the upper bound by summing parallel lines. The same optimum holds after imposing the **entire independent-set polytope on the union of any nine low-digit cosets**, for every such choice.

The slope-two 525-point construction in Appendix C occupies 105 residue cells with exactly five points each and misses 20. Its omitted low pairs $(x,b)=(x,z-2y)$ are $(0,2),(1,4),(3,3),(4,0)$. Thus its missing cells comprise the plane $z-2y-2x=2$ except for the line in that plane with $x=2$. Given at most nine target cells, some parallel plane contains at most one of them. Translate the missing plane there. An additional translation parallel to that plane can move the retained line through its single target, if present. All targets are now covered. Restrict this placement to the target cells and translate uniformly by the high-digit subgroup $(5R)^3$. This acts transitively within each cell and preserves independence. Each target point has inclusion probability $5/125=1/25$. Its restriction is therefore a convex combination of actual independent sets on the entire indicated union. The argument covers all three-cell block cuts expressed in the physical point variables. Higher-order relaxations that require shared pair or triple marginals on overlaps impose additional conditions. Their optimum is open here.

**Two further periodic relaxations.** For a fixed order-five period, the nonnegative translation-invariant Delsarte LP on the contracted graph has optimum **125 orbits** in both classes. On the group $G=R^3/\langle5t\rangle$, write $a(0)=1$, set $a=0$ on forbidden differences, and require $a\ge0,\widehat a\ge0$. The objective is $\widehat a(0)=\sum a$. The high-digit subgroup $J$ has size 25 and all its nonzero differences are forbidden by the one-orbit-per-cell bound. Hence
$$
 1=\sum_{j\in J}a(j)=\tfrac{25}{3125}\sum_{\chi\in J^\perp}\widehat a(\chi)\ge\widehat a(0)/125 .
$$
For equality the saved rational primal kernels give $\sum a=125$. Their constructor groups differences by simultaneous units and signed permutations preserving the period. The independent verifier expands the weights, checks physical forbidden differences, and checks all 3,125 quotient characters by reducing their integer exponent histograms modulo $1+X^5+X^{10}+X^{15}+X^{20}$. Each reduces to a nonnegative constant.

There is also a zero-deficit witness for the relaxation requiring only the **first moment of the high-digit colors** on each low queen line. Choose one five-orbit per low cell, represented by $q=r+5s$. For a low line in queen direction $v$, take $N=t\times v$. It is nonzero modulo five. The five quotient labels above that low line are distinguished by $N\cdot q\bmod25$. This quantity is invariant under both physical moves, its low digit is fixed on the line, and varying the high digit of $q$ realizes all five values. Independence on a full low line requires the five high digits of this invariant to be a permutation of $\mathbb F_5$. In particular their sum must vanish. The sum condition is affine-linear in the unknowns $s$ including the carries from $r$. All 325 such sum equations are simultaneously feasible for each period. The saved representatives satisfy every sum, but have repeated colors on 313 and 291 lines respectively. The independent verifier evaluates the physical integer dot products modulo 25.

## References

[AYM] L. Allison, C. N. Yee and M. McGaughey. Three Dimensional Queens Problems. Monash University, Department of Computer Science, Technical Report 89/130, manuscript dated 15 November 1988. [Author’s copy](https://allisons.org/ll/AlgDS/Recn/Queens3D/)

[BS] J. Bell and B. Stevens. A survey of known results and research areas for n-queens. Discrete Mathematics 309 (2009), 1–31. [doi:10.1016/j.disc.2007.12.043](https://doi.org/10.1016/j.disc.2007.12.043)

[BCS] T. Britz, N. J. Cavenagh and H. K. Sørensen. Maximal partial Latin cubes. Electronic Journal of Combinatorics 22 (2015), P1.81. [doi:10.37236/4726](https://doi.org/10.37236/4726)

[LRAT] L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp. Efficient certified RAT verification. CADE 26 (2017), 220–236. [arXiv:1612.02353](https://arxiv.org/abs/1612.02353)

[GKKK] E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov. On the volumes and affine types of trades. Electronic Journal of Combinatorics 27 (2020), P1.29. Preprint, 2018. [arXiv:1810.02296](https://arxiv.org/abs/1810.02296)

[HLS] Z. Halberstam, M. Lee and C. Schildkraut. Modular n-queens in higher dimensions. Preprint, 2026, version 1. [arXiv:2611.14754v1](https://arxiv.org/abs/2611.14754v1)

[Klarner] D. A. Klarner. Queen squares. Journal of Recreational Mathematics 12 (1979/80), 177–178.

[Kunt] T. Kunt. The n-Queens Problem in Higher Dimensions. Master’s thesis, Technische Universität Berlin, 2023. Preprint, 2024. [arXiv:2406.06260](https://arxiv.org/abs/2406.06260)

[Lovasz] L. Lovász. On the Shannon capacity of a graph. IEEE Transactions on Information Theory 25 (1979), 1–7. [doi:10.1109/TIT.1979.1055985](https://doi.org/10.1109/TIT.1979.1055985)

[Monsky] P. Monsky. Solution to problem E3162. American Mathematical Monthly 96 (1989), 258–259.

[PP] C. S. Pearson and M. S. Pearson. Queens on a Chessboard, Beyond 2D, subset-based program results. Entry for the cube of side 17 dated 24 October 2010. [Results table](https://lyndenlea.uk/nqueens/beyond2d.php?page=shortcut)

[Polya] G. Pólya. Über die “doppelt-periodischen” Lösungen des n-Damen-Problems. In W. Ahrens, Mathematische Unterhaltungen und Spiele, vol. 2, 2nd ed., B. G. Teubner, 1918, 364–374.

[Potapov] V. N. Potapov. Multidimensional Latin bitrade. Siberian Mathematical Journal 54 (2013), 317–324. Preprint, 2011, Proposition 2. [arXiv:1104.1295](https://arxiv.org/abs/1104.1295)

[Shapiro] H. D. Shapiro. Generalized Latin squares on the torus. Discrete Mathematics 24 (1978), 63–77. [doi:10.1016/0012-365X(78)90173-5](https://doi.org/10.1016/0012-365X(78)90173-5)

[Williams3] K. K. Williams. Torus Queen Independence. Preprint, 2024, version 3 (June 2026). [arXiv:2404.18237v3](https://arxiv.org/abs/2404.18237v3)

[Williams4] K. K. Williams. Torus Queen Independence. Preprint, 2024, version 4 (November 2026). [arXiv:2404.18237v4](https://arxiv.org/abs/2404.18237v4)

[Thesis] K. K. Williams. Hypercube Inequalities and Other Combinatorial Results. PhD thesis, University of Cambridge, 2025, Chapter 6. [doi:10.17863/CAM.131450](https://doi.org/10.17863/CAM.131450)
