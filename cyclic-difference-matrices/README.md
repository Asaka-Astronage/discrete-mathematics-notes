# Exact cyclic difference matrices for Erdős–Purdy block-size multiplicity

The archive contains 22 labelled matrices with blanks. They give pairwise balanced designs on 12 to 42 points. Each certificate was checked in two ways, by counting modular differences and by expanding every block and counting every unordered point pair. The matrices cover 12 pairs of parameters and nine distinct point counts. Several constructions have the same size distribution. Isomorphism classes were not enumerated. [Certificates](witnesses.json) · [Exact counts for every certificate](counts.csv) · [Problem 734](https://www.erdosproblems.com/734)

For example, take seven columns over the cyclic group of order six. One certificate yields 103 blocks on 42 points. Sizes 2, 3, 4 and 5 occur 18 times each, size 6 occurs 25 times, and size 7 occurs six times. All 861 pairs occur exactly once. Of the 25 size-six blocks, seven are column fibres. The largest multiplicity is 25. No optimality is claimed for this count.

## From rows to blocks

For an entry in column $a$ of row $j$, write $u_j(a)\in\mathbb Z/g\mathbb Z$. For each pair of distinct columns $a<b$, the differences $u_j(b)-u_j(a)$ over rows containing both entries must run through all residues exactly once. Use the $sg$ points $(a,x)$. Take each of the $s$ full column fibres as a block. For each row and shift $h$, take all points $(a,u_j(a)+h)$ in its support.

Pairs in the same column lie in precisely their fibre. For a pair in distinct columns, the difference selects the unique row, and the first point selects the unique shift. Thus if $c_t$ counts rows of size $t$, the block multiplicity is $g c_t+s\mathbf1_{t=g}$. Counting ordered pairs of columns gives $\sum_t t(t-1)c_t=g s(s-1)$.

**Conditional passage to every large point count.** Suppose a fixed $c$ works for every sufficiently large $g$, with $s_g\in\{g-1,g,g+1\}$ and at most $c$ rows of each size. For a requested $n$, take the first such $g$ with $g s_g\ge n$. The previous order gives $g s_g-n<g(g+1)-(g-1)(g-2)=4g-2$. Remove the excess points from at most four fibres and discard traces of size less than two. Each non-fibre block loses at most four points, so at most $5cg$ such blocks reach any given size. The fibres add at most $s_g$ blocks. Since $g/\sqrt n\to1$, the maximum multiplicity is eventually at most $(5c+2)\sqrt n$. The unproved hypothesis concerns **every sufficiently large order**. The certificates only supply individual orders $4,5,6,7$.

## Related constructions and verification

Erdős and Purdy asked for a uniform $O(\sqrt n)$ multiplicity bound and obtained an $O(n^{3/4})$ upper bound. Zribi considered exact shifted differences over prime fields. Bado studied difference families and packings. The November 26 work in the linked repository already treats restriction to other point counts, transitivity and obstructions for restrictions of finite planes. The results here serve as finite test cases for those approaches. The problem remains open. [Erdős and Purdy](https://users.renyi.hu/~p_erdos/1978-42.pdf) · [Zribi’s discussion](https://www.erdosproblems.com/forum/thread/734) · [Bado](https://www.researchgate.net/publication/412305325_Difference_families_and_pairwise_balanced_designs) · [Earlier proofs and references](https://github.com/1337isnot1337/solved-conjectures/tree/b4ea6bde48cf6ee64551d71da6e1e498873d586c/results/erdos-block-size-multiplicity)

A second table records restrictions of ten projective planes, including orders 9 and 49. The program computes the exact variance of the size of a random ambient line’s trace and counts block-size multiplicities after discarding traces of size zero or one. For $N=q^2+q+1$ and $n$ retained points the variance is $(nq/N)(1-n/N)$, by counting incidences of points and ordered distinct pairs. Random subsets, structured subsets and the small-order local search are finite samples. [Plane counts](plane-counts.csv) · [Plane calculation](plane_trunc.py)

An independent Claude reviewer checked the written reductions and the residue conditions. A separate implementation expanded all 22 certificates. On release the residue and expanded-pair checks were rerun, along with the complete table of plane counts. These are finite integer checks. No project A/B/C grade was assigned to this closed investigation, and it has no recorded ChatGPT review or Lean proof.

## Reproduction

Run from this directory using Python 3.10 or newer, with assertions enabled.

~~~sh
python3 -B verify.py
python3 -B plane_trunc.py | diff - plane-counts.csv
~~~

The JSON stores the modulus, column count and labelled rows. A null entry means the row omits that column. To generate examples, put Kissat on the search path. These three commands exercise the prescribed-profile encoding, the variable-profile encoding and the order-three symmetry encoding. The solver writes its witnesses in the current directory’s `out` subdirectory. Checking the archived certificates requires only Python.

~~~sh
python3 -B dmb_sat.py 4 3 '2:3,3:3' 0 20
python3 -B dmb_flex.py 4 3 3 6 0 20
python3 -B dmb_sym.py 4 minus 1 0 20
python3 -B verify.py out/*.json
~~~

A timeout leaves existence undecided. The release makes no exhaustive nonexistence claim for orders 8 or 9. [Fixed-profile search](dmb_sat.py) · [Variable-profile search](dmb_flex.py) · [Symmetric search](dmb_sym.py) · [Certificate verifier](verify.py)
