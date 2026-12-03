import Positivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

namespace BondGamma
open Finset Polynomial
open scoped BigOperators

section SourceConstruction
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Direct construction from (3.1). A proper block invokes the recursion.
The single-block term has weight zero in the truncated assignment. -/
noncomputable def blockMu (E : Edges V) (S : Finset V) : P := by
  classical
  exact if S.card = 1 then 1 else if ConnectedOn E S then
    -divided (fun B => if h : B ⊂ S then blockMu E B else 0) S else 0
termination_by S.card
decreasing_by exact card_lt_card (by assumption)

theorem divided_top (f g : Finset V → P) (S : Finset V) (hne : S.Nonempty)
    (small : ∀ B ⊂ S, f B = g B) :
    divided f S - divided g S = f S - g S := by
  apply mul_right_cancel₀ x_sub_one
  rw [sub_mul,divided_spec,divided_spec]
  have h := moment_top f g X S hne small
  have h' := moment_top f g 1 S hne small
  calc
    _ = (moment f X S - moment g X S) - (moment f 1 S - moment g 1 S) := by ring
    _ = _ := by rw [h,h']; ring

theorem blockMu_law : SourceLaw (blockMu (V := V)) where
  singleton E a := by rw [blockMu]; simp
  off E S hn := by
    classical
    have hcard : S.card ≠ 1 := by
      intro h; obtain ⟨u,rfl⟩ := card_eq_one.mp h; exact hn (conn_single E u)
    rw [blockMu]; simp [hcard,hn]
  recurrence E S hc hn := by
    classical
    let proper (B : Finset V) := if h : B ⊂ S then blockMu E B else 0
    have raw : blockMu E S = -divided proper S := by
      rw [blockMu]; simp [proper,show S.card ≠ 1 by omega,hc]
    have eq := divided_top (blockMu E) proper S hc.1 (fun B h => by simp [proper,h])
    have atTop : proper S = 0 := by simp [proper]
    rw [atTop,sub_zero,raw] at eq
    calc divided (blockMu E) S = (divided (blockMu E) S - divided proper S) + divided proper S := by ring
         _ = 0 := by rw [eq]; ring

end SourceConstruction

section Components
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A partition into the connected components: each block is connected
and no edge joins a block to the rest of the active set. -/
structure IsComponents (E : Edges V) {S : Finset V} (c : Finpartition S) : Prop where
  conn : ∀ B ∈ c.parts, ConnectedOn E B
  separate : ∀ B ∈ c.parts, ¬Joined E B (S \ B)

omit [Fintype V] in
theorem contained_in_component {E : Edges V} {S D : Finset V} {c : Finpartition S}
    (hc : IsComponents E c) (hd : ConnectedOn E D) (hS : D ⊆ S) (v : V) (hv : v ∈ D) :
    D ⊆ c.part v := by
  have hB := c.part_mem.mpr (hS hv)
  have hu : c.part v ∪ (S \ c.part v) = S :=
    (union_comm ..).trans (sdiff_union_of_subset (c.le hB))
  rcases conn_one_side hd (show D ⊆ c.part v ∪ (S \ c.part v) by rwa [hu]) disjoint_sdiff (hc.separate _ hB) with h | h
  · exact h
  · exact ((mem_sdiff.mp (h hv)).2 (c.mem_part (hS hv))).elim

omit [Fintype V] in
/-- With the same component count, refinement of the two partitions
cannot split any block. -/
theorem same_components {G H : Edges V} {S : Finset V} {p q : Finpartition S}
    (hHG : H ⊆ G) (hG : IsComponents G p) (hH : IsComponents H q)
    (hcount : p.parts.card = q.parts.card) : p = q := by
  classical
  let point (B : q.parts) : V := (q.nonempty_of_mem_parts B.property).choose
  have hPt (B : q.parts) : point B ∈ B.val := (q.nonempty_of_mem_parts B.property).choose_spec
  let toG (B : q.parts) : p.parts := ⟨p.part (point B),p.part_mem.mpr (q.le B.property (hPt B))⟩
  have sub (B : q.parts) : B.val ⊆ (toG B).val :=
    contained_in_component hG (conn_mono hHG (hH.conn B.val B.property)) (q.le B.property) _ (hPt B)
  have onto : Function.Surjective toG := by
    intro C
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts C.property
    let B : q.parts := ⟨q.part x,q.part_mem.mpr (p.le C.property hx)⟩
    have hxB : x ∈ B.val := q.mem_part (p.le C.property hx)
    exact ⟨B,Subtype.ext ((p.part_eq_of_mem (toG B).property (sub B hxB)).symm.trans
                           (p.part_eq_of_mem C.property hx))⟩
  have cards : Fintype.card q.parts = Fintype.card p.parts := by simpa using hcount.symm
  have inj : Function.Injective toG := (Fintype.bijective_iff_surjective_and_card toG).mpr
    ⟨onto,cards⟩ |>.1
  have same (B : q.parts) : (toG B).val = B.val := by
    apply Finset.Subset.antisymm _ (sub B)
    intro x hx
    let D : q.parts := ⟨q.part x,q.part_mem.mpr (p.le (toG B).property hx)⟩
    have hxD : x ∈ D.val := q.mem_part (p.le (toG B).property hx)
    have eq : toG D = toG B := Subtype.ext ((p.part_eq_of_mem (toG D).property (sub D hxD)).symm.trans
                           (p.part_eq_of_mem (toG B).property hx))
    exact (inj eq) ▸ hxD
  apply Finpartition.ext
  ext B
  constructor
  · intro hb
    obtain ⟨D,eq⟩ := onto ⟨B,hb⟩
    have heq := same D
    rw [eq] at heq
    change B = D.val at heq
    rw [heq]; exact D.property
  · intro hb
    let D : q.parts := ⟨B,hb⟩
    change D.val ∈ p.parts
    rw [←same D]; exact (toG D).property

/-- The actual (unsigned) product prescribed in source Proposition 2.2. -/
noncomputable def muOfParts (E : Edges V) {S : Finset V} (c : Finpartition S) : P :=
  ∏ B ∈ c.parts, blockMu E B

omit [Fintype V] in
theorem degree_sum {S : Finset V} (c : Finpartition S) :
    (∑ B ∈ c.parts, (B.card-1)) = S.card-c.parts.card := by
  have h : (∑ B ∈ c.parts, (B.card-1)) + c.parts.card = S.card := by
    calc _ = (∑ B ∈ c.parts, ((B.card-1)+1)) := by simp [Finset.sum_add_distrib]
         _ = ∑ B ∈ c.parts, B.card := by
           apply Finset.sum_congr rfl
           intro B hb
           have := card_pos.mpr (c.nonempty_of_mem_parts hb)
           omega
         _ = _ := c.sum_card_parts
  omega

omit [Fintype V] in
theorem signed_product (E : Edges V) {S : Finset V} (c : Finpartition S) :
    (-1 : P)^(S.card-c.parts.card) * muOfParts E c = ∏ B ∈ c.parts, signedF blockMu E B := by
  classical
  simp only [signedF,sign,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,muOfParts]
  rw [degree_sum]

/-- Simultaneous product and product-difference membership in the exact
rank, for a common component partition. -/
theorem component_gammas (G H : Edges V) {S : Finset V} (c : Finpartition S)
    (hHG : H ⊆ G) (hH : IsComponents H c) :
    let d := S.card-c.parts.card
    Gamma d ((-1 : P)^d * muOfParts G c) ∧
      Gamma d ((-1 : P)^d * (muOfParts G c - muOfParts H c)) := by
  classical
  let data := c.parts.toList.map (fun B => (B.card-1,signedF blockMu G B,signedF blockMu H B))
  have entries : ∀ e ∈ data, Gamma e.1 e.2.1 ∧ Gamma e.1 e.2.2 ∧ Gamma e.1 (e.2.1-e.2.2) := by
    intro e he
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp he
    have hb' : B ∈ c.parts := Finset.mem_toList.mp hb
    have cc := hH.conn B hb'
    exact ⟨(connected_positive blockMu_law G B (conn_mono hHG cc)).1,
      (connected_positive blockMu_law H B cc).1,connected_difference blockMu_law G H B hHG cc⟩
  have eq := Gamma.productDifference data entries
  dsimp only at eq ⊢
  rw [mul_sub,signed_product,signed_product]
  simp [data,List.map_map,Function.comp_def,degree_sum] at eq
  exact ⟨eq.1,eq.2.2⟩

end Components
section SimpleGraphs
variable {V : Type*} [Fintype V] [DecidableEq V]
open SimpleGraph

/-- Use both endpoint orders, so inclusion of simple graphs is edge inclusion. -/
noncomputable def edgeList (G : SimpleGraph V) : Edges V := by
  classical
  exact univ.filter (fun e => G.Adj e.1 e.2)

omit [DecidableEq V] in
theorem edgeList_mem (G : SimpleGraph V) (x y : V) :
    (x,y) ∈ edgeList G ↔ G.Adj x y := by classical simp [edgeList]

omit [DecidableEq V] in
theorem edgeList_mono {H G : SimpleGraph V} (hHG : H ≤ G) : edgeList H ⊆ edgeList G := by
  rintro ⟨x,y⟩ h
  exact (edgeList_mem G x y).mpr (hHG ((edgeList_mem H x y).mp h))

/-- Agreement of the finite cut test used throughout with mathlib's
usual path connectivity for this induced simple graph. -/
theorem induced_connected (G : SimpleGraph V) (S : Finset V) :
    ConnectedOn (edgeList G) S ↔ (G.induce (S : Set V)).Connected := by
  classical
  let J := G.induce (S : Set V)
  constructor
  · intro hc
    have nonempty : Nonempty (S : Set V) := by obtain ⟨x,hx⟩ := hc.1; exact ⟨⟨x,hx⟩⟩
    refine (SimpleGraph.connected_iff _).mpr ⟨?_,nonempty⟩
    intro x y
    change J.Reachable x y
    by_contra hn
    let A := S.filter (fun u => ∃ hu : u ∈ S, J.Reachable x ⟨u,hu⟩)
    have defA (z : V) : z ∈ A ↔ ∃ h : z ∈ S, J.Reachable x ⟨z,h⟩ := by
      change (_ ∈ S.filter _) ↔ _
      rw [mem_filter]; constructor
      · exact And.right
      · rintro ⟨h,hr⟩; exact ⟨h,h,hr⟩
    have sub : A ⊆ S := filter_subset .. 
    have hxA := (defA x.val).mpr ⟨x.property, SimpleGraph.Reachable.refl x⟩
    have hyA : y.val ∉ A := fun h => hn (by obtain ⟨_,hr⟩ := (defA y.val).mp h; exact hr)
    have hu : A∪(S\A) = S := (union_comm ..).trans (sdiff_union_of_subset sub)
    obtain ⟨e,he,hy⟩ := hc.2 A (S\A) ⟨x.val,hxA⟩ ⟨y.val,mem_sdiff.mpr ⟨y.property,hyA⟩⟩ hu disjoint_sdiff
    have extend (u w : V) (h : G.Adj u w) (hu : u ∈ A) (hw : w ∈ S\A) : False := by
      obtain ⟨hU,hr⟩ := (defA u).mp hu
      obtain ⟨hW,hnW⟩ := mem_sdiff.mp hw
      have adj : J.Adj ⟨u,hU⟩ ⟨w,hW⟩ := h
      exact hnW ((defA w).mpr ⟨hW,hr.trans adj.reachable⟩)
    have adj := (edgeList_mem G e.1 e.2).mp he
    exact hy.elim (fun h => extend _ _ adj h.1 h.2) (fun h => extend _ _ adj.symm h.2 h.1)
  · intro hc
    obtain ⟨x⟩ := hc.nonempty
    refine ⟨⟨x.val,x.property⟩,?_⟩
    rintro A B ⟨u,hu⟩ ⟨w,hw⟩ hU hd
    let u' : (S : Set V) := ⟨u,hU ▸ mem_union_left B hu⟩
    let w' : (S : Set V) := ⟨w,hU ▸ mem_union_right A hw⟩
    obtain ⟨walk⟩ := hc.preconnected u' w'
    obtain ⟨d,_,h1,h2⟩ := walk.exists_boundary_dart {z | z.val ∈ A} hu
        (fun h => disjoint_left.mp hd h hw)
    have adj : G.Adj d.toProd.1.val d.toProd.2.val := d.adj
    have hb : d.toProd.2.val ∈ B := (mem_union.mp (show d.toProd.2.val ∈ A∪B by rw [hU];exact d.toProd.2.property)).resolve_left h2
    exact ⟨_,(edgeList_mem G _ _).mpr adj, Or.inl ⟨h1,hb⟩⟩

omit [Fintype V] in
/-- A proper partition of S into two or more blocks uses only strict subsets. -/
theorem proper_part {S : Finset V} (p : Finpartition S) (hn : 1 < p.parts.card)
    (B : Finset V) (hb : B ∈ p.parts) : B ⊂ S := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨p.le hb,?_⟩
  rintro rfl
  have only : p.parts = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hb,by
    intro D hd
    by_contra hne
    have h := (p.disjoint hd hb hne).eq_bot_of_le (p.le hd)
    exact p.ne_empty hd h⟩
  simp [only] at hn

open scoped Classical in
/-- Direct comparison with the author's displayed (3.1). The conditions
on the summands are at least two blocks and connected *induced* graphs,
expressed using mathlib's connectivity, not the cut model. -/
theorem literal_recurrence (G : SimpleGraph V) (S : Finset V)
    (hc : (G.induce (S : Set V)).Connected) (hn : 1 < S.card) :
    blockMu (edgeList G) S =
    -∑ p : Finpartition S, if 1 < p.parts.card ∧ (∀ B ∈ p.parts, (G.induce (B : Set V)).Connected)
        then (∑ j ∈ range p.parts.card, (X : P)^j) * ∏ B ∈ p.parts, blockMu (edgeList G) B
        else 0 := by
  classical
  let E := edgeList G
  let proper (B : Finset V) := if h : B ⊂ S then blockMu E B else 0
  change blockMu E S = _
  have eq : blockMu E S = -divided proper S := by
    rw [blockMu]; simp [proper,show S.card ≠ 1 by omega,(induced_connected G S).mpr hc,E]
  rw [eq,divided]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : 1 < p.parts.card
  · have ep : (∏ B ∈ p.parts, proper B) = ∏ B ∈ p.parts, blockMu E B := by
      apply prod_congr rfl
      intro B hb
      simp [proper,proper_part p hp B hb]
    rw [ep]
    by_cases allgood : ∀ B ∈ p.parts, (G.induce (B : Set V)).Connected
    · rw [ite_eq_left ⟨hp,allgood⟩]
    · push Not at allgood
      obtain ⟨B,hB,hbad⟩ := allgood
      have zero := blockMu_law.off E B (fun h => hbad ((induced_connected G B).mp h))
      have bad : ¬(1<p.parts.card ∧ (∀ D ∈ p.parts, (G.induce (D : Set V)).Connected)) :=
        fun h => hbad (h.2 B hB)
      simp [bad,Finset.prod_eq_zero hB zero]
  · have pos := card_pos.mpr (p.parts_nonempty (by
        intro h; change S=∅ at h; simp [h] at hn))
    obtain ⟨B,one⟩ := card_eq_one.mp (show p.parts.card=1 by omega)
    have same : B=S := by simpa [one] using p.sup_parts
    simp [one,same,proper]

open scoped Classical in
/-- Any assignment on vertex subsets with the literal singleton and connected
recurrence of the paper has the same connected values. No hypothesis is
made on its values at disconnected vertex sets. -/
theorem identifies_source (G : SimpleGraph V) (m : Finset V → P)
    (single : ∀ x, m {x} = 1)
    (recurrence : ∀ S : Finset V, (G.induce (S : Set V)).Connected → 1 < S.card →
      m S = -∑ p : Finpartition S,
        if 1 < p.parts.card ∧ (∀ B ∈ p.parts, (G.induce (B : Set V)).Connected)
        then (∑ j ∈ range p.parts.card, (X : P)^j) * ∏ B ∈ p.parts, m B else 0)
    (S : Finset V) (hc : (G.induce (S : Set V)).Connected) :
    m S = blockMu (edgeList G) S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : 1 < S.card
    · rw [recurrence S hc hn,literal_recurrence G S hc hn]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with hp
      · congr 1
        apply Finset.prod_congr rfl
        intro B hb
        exact ih B (proper_part p hp.1 B hb) (hp.2 B hb)
      · rfl
    · have pos := card_pos.mpr ((induced_connected G S).mpr hc).1
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
      rw [single,blockMu_law.singleton]

/-- Standard component partition by graph reachability, including an empty
partition if the vertex type is empty. -/
noncomputable def standardParts (G : SimpleGraph V) : Finpartition (univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid G.reachableSetoid

theorem standard_mem (G : SimpleGraph V) (x y : V) :
    y ∈ (standardParts G).part x ↔ G.Reachable x y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem standard_components (G : SimpleGraph V) : IsComponents (edgeList G) (standardParts G) := by
  classical
  let p := standardParts G
  have part (B : Finset V) (hb : B ∈ p.parts) : ∃ x, p.part x=B := by
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts hb
    exact ⟨x,p.part_eq_of_mem hb hx⟩
  constructor
  · intro B hb
    obtain ⟨x,hx⟩ := part B hb
    have supp : (B : Set V) = (G.connectedComponentMk x).supp := by
      ext y
      change y ∈ B ↔ G.connectedComponentMk y = G.connectedComponentMk x
      rw [←hx,standard_mem,SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun h => h.symm,fun h => h.symm⟩
    apply (induced_connected G B).mpr
    rw [supp]
    exact SimpleGraph.ConnectedComponent.connected_toSimpleGraph _
  · intro B hb
    obtain ⟨x,hx⟩ := part B hb
    rintro ⟨e,he,hy⟩
    have noCross (u w : V) (adj : G.Adj u w) (hu : u ∈ B) (hw : w ∈ univ\B) : False := by
      rw [←hx,standard_mem] at hu
      exact (mem_sdiff.mp hw).2 (hx ▸ (standard_mem G x w).mpr (hu.trans adj.reachable))
    have adj := (edgeList_mem G e.1 e.2).mp he
    exact hy.elim (fun h => noCross _ _ adj h.1 h.2) (fun h => noCross _ _ adj.symm h.2 h.1)

theorem standard_count (G : SimpleGraph V) :
    (standardParts G).parts.card = Nat.card G.ConnectedComponent := by
  classical
  let p := standardParts G
  let v (b : p.parts) : V := (p.nonempty_of_mem_parts b.property).choose
  have hv (b : p.parts) : v b ∈ b.val := (p.nonempty_of_mem_parts b.property).choose_spec
  let get (b : p.parts) := G.connectedComponentMk (v b)
  have hget : Function.Bijective get := by
    constructor
    · intro a b h
      have hr := SimpleGraph.ConnectedComponent.exact h
      have eqA := p.part_eq_of_mem a.property (hv a)
      have hb : v b ∈ a.val := eqA ▸ (standard_mem G (v a) (v b)).mpr hr
      exact Subtype.ext ((p.part_eq_of_mem a.property hb).symm.trans (p.part_eq_of_mem b.property (hv b)))
    · intro C
      refine C.ind ?_
      intro x
      let b : p.parts := ⟨p.part x,p.part_mem.mpr (mem_univ x)⟩
      have hr := (standard_mem G x (v b)).mp (hv b)
      exact ⟨b,SimpleGraph.ConnectedComponent.sound hr.symm⟩
  simpa [Nat.card_eq_fintype_card,p] using Nat.card_congr (Equiv.ofBijective get hget)

/-- The source polynomial, obtained from (3.1) on each connected component
and the component product of Proposition 2.2. -/
noncomputable def mobius (G : SimpleGraph V) : P := muOfParts (edgeList G) (standardParts G)

/-- The exact basis used in the conjecture; c(j) are nonnegative integers. -/
def InGammaBasis (d : ℕ) (p : P) : Prop :=
  ∃ c : ℕ → ℕ, p = ∑ j ∈ range (d/2+1), (c j : P)*X^j*(1+X)^(d-2*j)

theorem Gamma.toBasis {d : ℕ} {p : P} (h : Gamma d p) : InGammaBasis d p := by
  classical
  induction h with
  | zero d => exact ⟨fun _ => 0,by simp⟩
  | atom j k =>
    refine ⟨fun i => if i=j then 1 else 0,?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne]
    · intro hn
      exact (hn (mem_range.mpr (by omega))).elim
  | add _ _ ih1 ih2 =>
    obtain ⟨c,hc⟩ := ih1
    obtain ⟨f,hf⟩ := ih2
    exact ⟨fun j => c j + f j,by simp [hc,hf,add_mul,Finset.sum_add_distrib]⟩

/-- González D'León–Wachs, Conjecture 4.12, both statements on all finite
simple graphs. A spanning subgraph is a graph on the same vertex type. -/
theorem conjecture_4_12 (G : SimpleGraph V) :
    let d := Fintype.card V - Nat.card G.ConnectedComponent
    InGammaBasis d ((-1 : P)^d * mobius G) ∧
    ∀ H : SimpleGraph V, H ≤ G → Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent →
      InGammaBasis d ((-1 : P)^d * (mobius G - mobius H)) := by
  classical
  dsimp only
  constructor
  · have h := (component_gammas (edgeList G) (edgeList G) (standardParts G) Subset.rfl (standard_components G)).1.toBasis
    simpa [mobius,standard_count] using h
  · intro H hHG sameCount
    have eq := same_components (edgeList_mono hHG) (standard_components G) (standard_components H)
      (by rw [standard_count,standard_count,sameCount])
    have h := (component_gammas (edgeList G) (edgeList H) (standardParts H) (edgeList_mono hHG)
      (standard_components H)).2.toBasis
    unfold mobius
    rw [eq]
    simpa only [Finset.card_univ,standard_count,sameCount] using h

end SimpleGraphs

#print axioms BondGamma.identifies_source
#print axioms BondGamma.literal_recurrence
#print axioms BondGamma.conjecture_4_12

end BondGamma
