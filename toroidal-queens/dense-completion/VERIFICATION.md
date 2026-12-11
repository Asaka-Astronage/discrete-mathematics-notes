# Verification ledger

The manuscript combines general proofs, Lean theorems, finite enumerations and SAT exclusions. The table identifies the evidence for each result. The scripts and witnesses needed to regenerate the finite proof inputs are included. The original compressed proof files total 900,605,483 bytes. The generator and hash manifest below reproduce the certificates.

| Result | Evidence |
|---|---|
| Theorems 1 and 3 | Lean formalizations of four-hole completion and the prime Klarner obstruction |
| Theorem 2 | Lean proves the guarantee through $M_{d-1}$. The proof of the surplus recurrence, including $d=4,h=14$, is in §4. The referee independently checked the endpoint and the avoiding-lines count. |
| Theorem 4 | Two dense-layer searches at 11 and 13, independent layer and physical blocker enumerations at 17, and a third audit without nonlinear-anchor symmetry reduction |
| Theorem 5 | Fourier/variance proof for general $d$. Lean checks the cubic variance and the stated bounds at 5, 7 and 35. |
| Appendix A and the order-25 ceiling | Coordinate witnesses, analytic reductions, independently regenerated CNFs and 643 checked LRAT proofs |
| Abstract lifting and side-25 relaxations | Algebraic proof, pairwise coset checks, rational primal/dual data, cyclotomic reductions and first-moment witnesses |

## Portable witness and manuscript check

Run from the package root. The checker itself uses the Python standard library. It exits with an exception on any failed check.

```sh
PY=python3
"$PY" scripts/verify_package.py > VERIFICATION_RUN.log
cat VERIFICATION_RUN.log
```

The 20 geometric JSON files and one manifest total **550,847 bytes**. The checker fixes their expected names, side lengths, dimensions and point counts independently. It tests every unordered pair by circular coordinate lengths and separately counts every signed-direction projection using a unit pivot. For the 109-, 157- and 277-point maximal sets it tests every unused cell for an occupied line. For the four side-25 packings it exhausts possible stabilizer translations using the image of a fixed point. Stabilizer orders for the slope-two, orbitB, micro6 and micro7 sets are 25, 25, 1 and 1. The slope-two occupancy pattern also verifies the nine-coset argument. Each phantom passes 78 pairwise quotient histograms and has zero common points in the intersection of its 13 views. Direct enumeration gives 5,712 rooted side-five seven-sets. For all valid slopes at 11, 13 and 17 an independent physical check confirms maximum common blocker overlap four. [Checker](scripts/verify_package.py) · [Run transcript](VERIFICATION_RUN.log)

The checker regenerates TeX from Markdown and compares the result byte for byte. Its linter checks grouping, display/inline mathematics, environments, text-mode escaping, duplicate keys and all label references and citations. The manuscript compiles with Tectonic using the AMS article class and its stated packages. [Renderer](scripts/render_tex.py) · [Standalone TeX](paper.tex)

## Lean 4

The checked declaration `forbidden_slice_bound` gives the exponential slice bound. The stronger slice inequality involving $H_r+1$, including the numerical bounds 620 and 2396, is derived in the paper from four-hole completion and the full-placement obstruction.

This package includes the project source and pins Mathlib by Git revision for use elsewhere. The proof sources match the offline checkout. Lean is **4.37.0-rc1**, Mathlib is **31ce06eaadf4a200c0e1407c5f10953cf606b8f8**. Its 30 project modules contain **120 public theorems**, zero `sorry` occurrences and zero custom `axiom` declarations. During assembly the original project built with warnings treated as errors, and the axiom inspection passed for all 120 declarations. The only foundational axioms reported were `propext`, `Classical.choice` and `Quot.sound`. [Inspection commands](lean/VerifyAxioms.lean)

With Elan installed, build from the pinned Mathlib revision and inspect the axioms used by every public theorem.

```sh
(
  cd lean
  lake exe cache get
  lake --wfail build
  python3 check_axioms.py
)
```

### Public declarations by module

The checker extracts public theorem declarations from the source and compares their names with every line of compiler output. Private support lemmas are outside the count.

| Module | Count | Public declarations |
|---|---:|---|
| [AvoidingLines](lean/ToroidalQueens/AvoidingLines.lean) | 3 | `avoiding_count`, `avoiding_count_gt`, `lines_avoiding_pencil` |
| [Basic](lean/ToroidalQueens/Basic.lean) | 4 | `aligned_iff_line`, `full_unique`, `side_two_card_le_one`, `side_two_max` |
| [BlockPropagation](lean/ToroidalQueens/BlockPropagation.lean) | 3 | `time_zero_missing`, `blocked_plane_single`, `propagate_block` |
| [Blockers](lean/ToroidalQueens/Blockers.lean) | 7 | `normalise_eq`, `normals_card`, `axis_dir`, `height_axis`, `mem_klarner`, `klarner_indep`, `klarner_full` |
| [Coordinates](lean/ToroidalQueens/Coordinates.lean) | 6 | `label_sub`, `centered_horizontal`, `centered_vacant`, `one_proposal`, `coord_horizontal`, `coord_blocks` |
| [CriticalPencil](lean/ToroidalQueens/CriticalPencil.lean) | 1 | `critical_pencil` |
| [ExpCompletion](lean/ToroidalQueens/ExpCompletion.lean) | 4 | `exp_completion`, `all_side_completion`, `side_two_sharp`, `forbidden_slice_bound` |
| [FourGraph](lean/ToroidalQueens/FourGraph.lean) | 2 | `matching_singletons`, `rectangle_singleton` |
| [FourHoles](lean/ToroidalQueens/FourHoles.lean) | 2 | `four_hole_addable`, `four_holes` |
| [FullLines](lean/ToroidalQueens/FullLines.lean) | 2 | `full_line_hits`, `full_contains_addable` |
| [HeavyBox](lean/ToroidalQueens/HeavyBox.lean) | 3 | `slice_fiber_card`, `axial_mass`, `heavy_box` |
| [HigherDim](lean/ToroidalQueens/HigherDim.lean) | 2 | `M_succ`, `higher_completion` |
| [Homotheties](lean/ToroidalQueens/Homotheties.lean) | 1 | `homothety_bound` |
| [Klarner](lean/ToroidalQueens/Klarner.lean) | 8 | `twice_M`, `binary_bound`, `height_add`, `height_smul`, `height_sub`, `height_ne_zero`, `mem_directions`, `directions_card` |
| [Obstruction](lean/ToroidalQueens/Obstruction.lean) | 3 | `blockers_card`, `mem_blockers_iff`, `klarner_obstruction` |
| [OddCompletion](lean/ToroidalQueens/OddCompletion.lean) | 4 | `Aligned.symm`, `addable_of_missing`, `insert_indep`, `odd_exp_completion` |
| [Pencil](lean/ToroidalQueens/Pencil.lean) | 3 | `ray_signed`, `ray_has_one`, `ray_separation` |
| [PlanarBounds](lean/ToroidalQueens/PlanarBounds.lean) | 8 | `sum_residue_power`, `full_plane_label_sum`, `even_plane_not_full`, `even_deficit`, `even_gap_ge_threshold`, `three_square_obstruction`, `three_plane_not_full`, `three_divides_cube_gap` |
| [PlanarCompletion](lean/ToroidalQueens/PlanarCompletion.lean) | 4 | `aligned_plane`, `indep_plane_iff`, `odd_sum`, `odd_plane_one_hole` |
| [PlaneCounts](lean/ToroidalQueens/PlaneCounts.lean) | 8 | `label_point`, `companion_point`, `point_recover`, `label_project`, `companion_project`, `inPlane_eq`, `time_injOn`, `plane_count` |
| [Propagation](lean/ToroidalQueens/Propagation.lean) | 4 | `signed_step`, `view_injective_on`, `line_meets_holes`, `transverse_label_missing` |
| [ResiduePlanes](lean/ToroidalQueens/ResiduePlanes.lean) | 3 | `dot_comm`, `residue_kernel_count`, `residue_plane_capacity` |
| [ResidueShadow](lean/ToroidalQueens/ResidueShadow.lean) | 5 | `shadow_variance`, `residue_shadow_bound`, `five_exactly_divides`, `seven_exactly_divides`, `side_thirtyfive` |
| [SignedPencil](lean/ToroidalQueens/SignedPencil.lean) | 7 | `code_count`, `code_signed`, `code_at`, `code_separates`, `off_pencil_pair`, `axis_avoids_pencil`, `pencil_code` |
| [Singletons](lean/ToroidalQueens/Singletons.lean) | 5 | `enumerate_four`, `axial_counts`, `exists_coordinate_single`, `singleton_star`, `all_four_singletons` |
| [Slices](lean/ToroidalQueens/Slices.lean) | 9 | `plug_at`, `plug_other`, `plug_drop`, `drop_injOn`, `card_le_capacity`, `mem_slice`, `slice_indep`, `sum_slice_card`, `lift_slice_bound` |
| [SquareProjections](lean/ToroidalQueens/SquareProjections.lean) | 3 | `two_labels_determine`, `square_of_trade`, `three_projection_contradiction` |
| [SquareTrade](lean/ToroidalQueens/SquareTrade.lean) | 1 | `quarter_turn_trade` |
| [ThinSlice](lean/ToroidalQueens/ThinSlice.lean) | 3 | `mass_sum`, `full_axis_hits`, `thin_slice` |
| [Tilted](lean/ToroidalQueens/Tilted.lean) | 2 | `tilt_horizontal`, `tilted_single_gives_coordinate` |
| **Total** | **120** | |

## LRAT record and scope

Each case stores DIMACS input, an LRAT derivation and its parameters. The JSON manifest records SHA-256 digests of the compressed and decompressed files, clause and proof-line counts, solver exit code and checker status. The bundled copy has SHA-256 **458d868433a1c67bff5b6bb65213beda364a3113a59cae83ff277c89bbb26740**. [Manifest](witnesses/certs_manifest.json) · [Reduction and checker source](scripts/lrat/)

| Geometry | Cases | LRAT lines | Coverage |
|---|---:|---:|---|
| $Q_3(7)\le19$ | 11 | 456,883 | Largest planar layer, symmetry reduction, remaining layers capped |
| $Q_3(8)\le28$ | 14 | 1,769,344 | Missing triples among 32 clique classes |
| $Q_3(10)\le52$ | 420 | 9,448,657 | 12 first seven-sets × 35 choices of four additional full parity classes |
| Slope-two quotient at 25 | 16 | 1,486,681 | Missing low triples modulo translations, units and reflection |
| Seven direct order-25 quotients | 182 | 8,902,326 | Seven period classes × 26 missing-triple cases |
| **Total** | **643** | **22,063,891** | **26,767,375 input clauses** |

The remaining 16 admissible primitive-period classes contain an invertible image of the solved slope-two graph. The input generator verifies every nonzero multiple of each required direction under each embedding. Larger packings would contain a packing at the excluded target size by deletion. The machine certificates prove UNSAT for the generated clauses. The geometric covering and equivalence arguments are in Appendices A and C. [Embeddings](scripts/lrat/embeddings.json)

**Assembly replay.** All 643 archived pairs passed hash checks and the independent C++ empty-clause checker. A separate run regenerated all 643 formulas from the geometry and matched every CNF hash and case parameter. The packaged generator also supports input-only replay against the bundled manifest without a solver or proof archive. The lightweight witness check validates the manifest separately.

```sh
# From this package's root, regenerate inputs without storing the proof archive
PY=python3
PYTHONDONTWRITEBYTECODE=1 QUEENS_CHECK_INPUTS=1 "$PY" scripts/lrat/generate.py

```

For regeneration **from the portable source** use an empty temporary directory. The historical hashes in the manifest are tied to the solver, solver version and compression output used to produce them. This needs a C++17 compiler, CaDiCaL 3.1.0 and Python 3.11+. The checker validates every proof before compression and again on replay. The archived manifest supplies the comparison independently of regeneration.

```sh
PKG="$PWD"
PY=python3
BUILD=$(mktemp -d)
cp -R scripts/lrat "$BUILD/certs"
(
  cd "$BUILD/certs"
  clang++ -std=c++17 -O3 -Wall -Wextra verify_lrat.cpp -o verify_lrat
  "$PY" test_lrat.py
  QUEENS_REGENERATE=1 "$PY" generate.py
  cp "$PKG/witnesses/certs_manifest.json" manifest.json
  "$PY" verify_all.py
)
```

Appendix B, Theorem B.1 is Theorem 4 of the Wave 2 completion report. Theorem 4 in the main text concerns exact dense thresholds.

## Independent finite enumerations

| Audit | Independent method and findings |
|---|---|
| Wave 2, sides 11 and 13 | Enumerating completed layers with simultaneous vertex deletions yielded 6,048 and 38,016 normalized feasible collections. Enumerating punctured layers gave the same rigidity. The referee regenerated permutations without gap-dilation normalization, confirmed the full classifications and found blocker overlap four. |
| Wave 2, small boards and quotients | The first referee's separate SAT encodings exhausted 450 rooted side-seven cases, 465 side-eight cases, 1,008 side-ten cases and 276 slope-two quotient cases. The referee inspected the other period reductions and their logs. Wave 4 supplied the independently replayable LRAT archive. |
| Wave 2, abstract and quantitative results | The first audit directly checked both masses four and five at sides five and 25, rederived the dual-plane incidence counts and determinant bound, regenerated signed weights and independently optimized the LP numerically. The exact bounds rest on rational primal/dual certificates. |
| Wave 3, Theorems 1 and 2 | The second referee independently enumerated the 24 triples, the three classes of sizes 6, 6, 12, and maximal-minor gcds 8, 1, 9. It checked trade squares on prime and composite rings through side 49, propagation on tilted slices, and the recurrence numerically to dimension 40. Structured endpoint searches at 7, 11 and 13 complemented the algebraic proof. |
| Wave 3, side 17 | The two original implementations cover 8,262 normalized nonlinear anchors through 22 symmetry classes. The separate referee code exhausts all 8,262 directly with 1,466,624 candidate partners. No five-partner collection survived. The 14 affine anchors yielded 6,782,208 five-partner sets. Direct full enumeration gave 120 normalized full placements, hence 2,040 in total. Physical checks found maximum squared sum 18 over 12,376 six-sets and maximum blocker overlap four. |
| Wave 3, side 25 | The referee checked stabilizers and both period classes, at most four blockable directions and the nine-coset construction. Both rational quotient kernels have 3,125 nonnegative Fourier coefficients. In each class all 325 carry sums hold, with 313 and 291 repeated-color lines. Of the 64 fixed-core repair queries, 51 were counting-rigid and 13 nontrivial. The bundled repair drivers require solver exit 20. |

The dense counts, the independent punctured-layer check, both symmetry-reduced side-17 enumerations, physical plane bounds, square table, six composite LP vectors, two quotient kernels, 650 carry sums and both encodings of the 64 local repairs were replayed during assembly. For the unreduced six-layer search and direct full count the figures above are from the independent referee's saved runs. The 96 MILP neighborhoods and 4,250 union matchings are restricted searches. Their coverage is described in Appendix C.

Run these commands from the package root. The independent Python side-17 and LP programs use NumPy. The two repair encodings use Kissat and CaDiCaL. The temporary directory holds binaries and reconstructed fixed cores.

```sh
PKG="$PWD"
PY=python3
BUILD=$(mktemp -d)
export PYTHONDONTWRITEBYTECODE=1
"$PY" scripts/finite/trade_lemma.py
"$PY" scripts/finite/dense_rows.py 11 6
"$PY" scripts/finite/dense_rows.py 13 8
"$PY" scripts/finite/check_rigidity.py 11 6
"$PY" scripts/finite/check_rigidity.py 13 8
clang++ -std=c++17 -O3 scripts/finite/layers17.cpp -o "$BUILD/layers17"
clang++ -std=c++17 -O3 scripts/finite/verify_plane17.cpp -o "$BUILD/plane17"
clang++ -std=c++17 -O3 scripts/finite/six_layers17.cpp -o "$BUILD/direct17"
"$BUILD/layers17"
"$BUILD/plane17"
"$PY" scripts/finite/verify17.py
"$BUILD/direct17" six
"$BUILD/direct17" full
(
  cd scripts/relaxations
  "$PY" verify_lp.py
  "$PY" verify_quotient.py
  "$PY" verify_carry.py
)
(
  cd "$BUILD"
  "$PY" "$PKG/scripts/finite/repair.py"
  "$PY" "$PKG/scripts/finite/check_repairs.py"
)
```

## Checks of this release

The package verifier reproduced the witness transcript byte for byte. Rebuilding the TeX yielded the same text on all 18 pages. The pinned Lean build and public-declaration check passed for 120 theorems. All 643 geometric inputs matched the archived CNF hashes, and both replay drivers checked all 643 proof pairs. Eleven fresh side-seven solver runs also matched the original raw and compressed hashes. The second driver rejected 15 altered proofs and five weakened inputs. [Independent replay driver](supplement/replay_all.py) · [Further numerical checks](supplement/README.md)
