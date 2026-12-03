import Formal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
The graph is specified by a finite list (here a finset) of endpoint pairs.
Crossing a cut is symmetric in the two parts. Reversing or duplicating
the representation of an edge cannot change connectivity.
-/
namespace BondGamma
open Finset Polynomial
open scoped BigOperators

section Cuts
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (V × V)

def Crosses (e : V × V) (A B : Finset V) : Prop :=
  e.1 ∈ A ∧ e.2 ∈ B ∨ e.1 ∈ B ∧ e.2 ∈ A
def Joined (E : Edges V) (A B : Finset V) : Prop :=
  ∃ e ∈ E, Crosses e A B
def ConnectedOn (E : Edges V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A B, A.Nonempty → B.Nonempty → A ∪ B = S → Disjoint A B → Joined E A B

omit [DecidableEq V] in
theorem joined_comm (E : Edges V) (A B : Finset V) : Joined E A B ↔ Joined E B A := by
  simp only [Joined,Crosses,or_comm]

theorem joined_union (E : Edges V) (A B C : Finset V) :
    Joined E A (B ∪ C) ↔ Joined E A B ∨ Joined E A C := by
  constructor
  · rintro ⟨e,he,h⟩
    rcases h with h | h
    · rcases mem_union.mp h.2 with hb | hc
      · exact Or.inl ⟨e,he,Or.inl ⟨h.1,hb⟩⟩
      · exact Or.inr ⟨e,he,Or.inl ⟨h.1,hc⟩⟩
    · rcases mem_union.mp h.1 with hb | hc
      · exact Or.inl ⟨e,he,Or.inr ⟨hb,h.2⟩⟩
      · exact Or.inr ⟨e,he,Or.inr ⟨hc,h.2⟩⟩
  · rintro (⟨e,he,h⟩ | ⟨e,he,h⟩)
    · exact ⟨e,he,h.elim (fun a => Or.inl ⟨a.1,mem_union_left _ a.2⟩)
                         (fun a => Or.inr ⟨mem_union_left _ a.1,a.2⟩)⟩
    · exact ⟨e,he,h.elim (fun a => Or.inl ⟨a.1,mem_union_right _ a.2⟩)
                         (fun a => Or.inr ⟨mem_union_right _ a.1,a.2⟩)⟩

theorem joined_insert (E : Edges V) (e : V × V) (A B : Finset V) :
    Joined (insert e E) A B ↔ Crosses e A B ∨ Joined E A B := by
  simp [Joined]

omit [DecidableEq V] in
theorem joined_mono {E : Edges V} {A B C D : Finset V}
    (hA : A ⊆ C) (hB : B ⊆ D) (h : Joined E A B) : Joined E C D := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim (fun hx => Or.inl ⟨hA hx.1,hB hx.2⟩)
                     (fun hx => Or.inr ⟨hB hx.1,hA hx.2⟩)⟩

theorem conn_mono {E F : Edges V} {S : Finset V} (hEF : E ⊆ F)
    (h : ConnectedOn E S) : ConnectedOn F S := by
  refine ⟨h.1,fun A B hA hB hu hd => ?_⟩
  obtain ⟨e,he,hc⟩ := h.2 A B hA hB hu hd
  exact ⟨e,hEF he,hc⟩

theorem conn_single (E : Edges V) (a : V) : ConnectedOn E {a} := by
  refine ⟨⟨a,mem_singleton_self a⟩,?_⟩
  rintro A B ⟨x,hx⟩ ⟨y,hy⟩ hu hd
  have hx' : x ∈ ({a} : Finset V) := hu ▸ (mem_union_left B hx)
  have hy' : y ∈ ({a} : Finset V) := hu ▸ (mem_union_right A hy)
  simp only [mem_singleton] at hx' hy'
  subst x; subst y
  exact (disjoint_left.mp hd hx hy).elim

/-- A connected induced set cannot meet both sides of an edge-free cut. -/
theorem conn_one_side {E : Edges V} {S A B : Finset V} (hc : ConnectedOn E S)
    (hS : S ⊆ A ∪ B) (hd : Disjoint A B) (hj : ¬ Joined E A B) :
    S ⊆ A ∨ S ⊆ B := by
  classical
  by_contra hn
  push Not at hn
  have nA : (S ∩ A).Nonempty := by
    by_contra! h
    apply hn.2
    intro x hx
    rcases mem_union.mp (hS hx) with ha | hb
    · exact ((notMem_empty x) (h ▸ mem_inter.mpr ⟨hx,ha⟩)).elim
    · exact hb
  have nB : (S ∩ B).Nonempty := by
    by_contra! h
    apply hn.1
    intro x hx
    rcases mem_union.mp (hS hx) with ha | hb
    · exact ha
    · exact ((notMem_empty x) (h ▸ mem_inter.mpr ⟨hx,hb⟩)).elim
  have hu : (S ∩ A) ∪ (S ∩ B) = S := by ext x; grind
  exact hj (joined_mono inter_subset_right inter_subset_right
    (hc.2 _ _ nA nB hu (hd.mono inter_subset_right inter_subset_right)))

/-- Inside either side of a connected graph split by removing ab,
the old edges already connect that side. -/
theorem side_connected {H : Edges V} {a b : V} {A B : Finset V}
    (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) (hj : ¬Joined H A B)
    (hc : ConnectedOn (insert (a,b) H) (A∪B)) : ConnectedOn H A := by
  refine ⟨⟨a,ha⟩,?_⟩
  intro Y Z hY hZ hu hdis
  have subY : Y ⊆ A := hu ▸ subset_union_left
  have subZ : Z ⊆ A := hu ▸ subset_union_right
  have obs (D F : Finset V) (hD : D.Nonempty) (hDF : D ∪ F = A)
      (hdis' : Disjoint D F) (hna : a ∉ D) : Joined H D F := by
    have hDA : D ⊆ A := hDF ▸ subset_union_left
    have hcut := hc.2 D (F ∪ B) hD ⟨b,mem_union_right F hb⟩ (by rw [←union_assoc,hDF])
      (Finset.disjoint_union_right.mpr ⟨hdis',hd.mono_left hDA⟩)
    rcases (joined_insert ..).mp hcut with he | ho
    · rcases he with hl | hr
      · exact (hna hl.1).elim
      · exact (disjoint_left.mp hd (hDA hr.2) hb).elim
    · rcases (joined_union ..).mp ho with h | h
      · exact h
      · exact (hj (joined_mono hDA (fun _ hx => hx) h)).elim
  by_cases hay : a ∈ Y
  · exact (joined_comm ..).mp (obs Z Y hZ (union_comm Z Y ▸ hu) hdis.symm
      (disjoint_left.mp hdis hay))
  · exact obs Y Z hY hu hdis hay

theorem insert_swap_conn (H : Edges V) (a b : V) (S : Finset V) :
    ConnectedOn (insert (a,b) H) S ↔ ConnectedOn (insert (b,a) H) S := by
  simp only [ConnectedOn, joined_insert, Crosses]
  grind

theorem newly_connected {H : Edges V} {a b : V} {S : Finset V}
    (hc : ConnectedOn (insert (a,b) H) S) (hn : ¬ConnectedOn H S) :
    ∃ A B, A ∪ B = S ∧ a ∈ A ∧ b ∈ B ∧ Disjoint A B ∧
      ¬Joined H A B ∧ ConnectedOn H A ∧ ConnectedOn H B := by
  classical
  have miss : ¬∀ A B, A.Nonempty → B.Nonempty → A ∪ B = S → Disjoint A B → Joined H A B :=
    fun h => hn ⟨hc.1,h⟩
  push Not at miss
  obtain ⟨A,B,nA,nB,hu,hd,hj⟩ := miss
  have cross := ((joined_insert ..).mp (hc.2 A B nA nB hu hd)).resolve_right hj
  have both (A B : Finset V) (hu : A ∪ B = S) (ha : a ∈ A) (hb : b ∈ B)
      (hd : Disjoint A B) (hj : ¬Joined H A B) : ConnectedOn H A ∧ ConnectedOn H B := by
    have hc' : ConnectedOn (insert (a,b) H) (A∪B) := hu ▸ hc
    have hc'' := (insert_swap_conn H a b (B∪A)).mp (union_comm B A ▸ hc')
    exact ⟨side_connected ha hb hd hj hc',
      side_connected hb ha hd.symm (fun h => hj ((joined_comm ..).mp h)) hc''⟩
  rcases cross with h | h
  · exact ⟨A,B,hu,h.1,h.2,hd,hj,both A B hu h.1 h.2 hd hj⟩
  · have hu' : B ∪ A = S := (union_comm ..).trans hu
    have hj' : ¬Joined H B A := fun h => hj ((joined_comm ..).mp h)
    exact ⟨B,A,hu',h.1,h.2,hd.symm,hj',both B A hu' h.1 h.2 hd.symm hj'⟩

end Cuts
section Quotients
variable {V : Type*} [Fintype V] [DecidableEq V]

def mapEdges (f : V → V) (E : Edges V) : Edges V :=
  E.image (fun e => (f e.1, f e.2))
def pull (f : V → V) (B : Finset V) : Finset V :=
  univ.filter (fun x => f x ∈ B)
@[simp] theorem mem_pull (f : V → V) (B : Finset V) (x : V) :
    x ∈ pull f B ↔ f x ∈ B := by simp [pull]
theorem joined_map (f : V → V) (E : Edges V) (A B : Finset V) :
    Joined (mapEdges f E) A B ↔ Joined E (pull f A) (pull f B) := by
  unfold Joined mapEdges
  constructor
  · rintro ⟨e,he,hc⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact ⟨p,hp,by simpa [Crosses] using hc⟩
  · rintro ⟨p,hp,hc⟩
    exact ⟨_,mem_image_of_mem _ hp,by simpa [Crosses] using hc⟩

def collapse (v : V) (T : Finset V) (x : V) : V := if x ∈ T then v else x

omit [Fintype V] in
theorem collapse_image {v : V} (T S : RootSets v) :
    S.val.image (collapse v T.val) = (shrink T S).val := by
  ext x
  change (x ∈ S.val.image _) ↔ x ∈ insert v (S.val \ T.val)
  simp only [mem_image,mem_insert,mem_sdiff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases h : y ∈ T.val <;> simp [collapse,h,hy]
  · rintro (hx | ⟨hs,ht⟩)
    · exact ⟨v,S.property,by simp [collapse,T.property,hx]⟩
    · exact ⟨x,hs,by simp [collapse,ht]⟩

/-- A side of a cut which contains the whole tube or avoids it is saturated
for the contraction map. -/
theorem saturated {v : V} (T : RootSets v) (A : Finset V)
    (sat : T.val ⊆ A ∨ Disjoint T.val A) :
    pull (collapse v T.val) (A.image (collapse v T.val)) = A := by
  ext x
  simp only [mem_pull,mem_image]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  by_cases ht : x ∈ T.val
  · rcases sat with h | h
    · exact h ht
    · have hy' : y ∉ T.val := fun hyt => disjoint_left.mp h hyt hy
      have : y = v := by simpa [collapse,ht,hy'] using he
      exact (hy' (this ▸ T.property)).elim
  · by_cases hyt : y ∈ T.val
    · have : v = x := by simpa [collapse,ht,hyt] using he
      exact (ht (this ▸ T.property)).elim
    · have : y = x := by simpa [collapse,ht,hyt] using he
      simpa [←this] using hy

theorem conn_map_forward (f : V → V) (E : Edges V) (S : Finset V)
    (hc : ConnectedOn E S) : ConnectedOn (mapEdges f E) (S.image f) := by
  refine ⟨hc.1.image f,?_⟩
  intro A B nA nB hu hd
  have pullN (C : Finset V) (h : C ⊆ S.image f) (nC : C.Nonempty) :
      (S ∩ pull f C).Nonempty := by
    obtain ⟨x,hx⟩ := nC
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (h hx)
    exact ⟨y,mem_inter.mpr ⟨hy,(mem_pull ..).mpr hx⟩⟩
  have hA := pullN A (hu ▸ subset_union_left) nA
  have hB := pullN B (hu ▸ subset_union_right) nB
  have u : (S ∩ pull f A) ∪ (S ∩ pull f B) = S := by
    ext x
    have hall (hx : x ∈ S) : f x ∈ A ∪ B := hu ▸ mem_image_of_mem f hx
    simp only [mem_union,mem_inter,mem_pull] at *
    grind
  have dis : Disjoint (S ∩ pull f A) (S ∩ pull f B) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hd ((mem_pull ..).mp (mem_inter.mp hx).2)
      ((mem_pull ..).mp (mem_inter.mp hy).2)
  exact (joined_map ..).mpr (joined_mono inter_subset_right inter_subset_right (hc.2 _ _ hA hB u dis))

theorem conn_shrink {v : V} (T S : RootSets v) (E : Edges V)
    (hTS : T ≤ S) (hT : ConnectedOn E T.val) :
    ConnectedOn (mapEdges (collapse v T.val) E) (shrink T S).val ↔ ConnectedOn E S.val := by
  let f := collapse v T.val
  rw [← collapse_image]
  refine ⟨?_,conn_map_forward _ _ _⟩
  intro hc
  refine ⟨⟨v,S.property⟩,?_⟩
  intro A B nA nB hu hd
  by_contra hj
  have sides := conn_one_side hT (hu ▸ hTS) hd hj
  have satA : T.val ⊆ A ∨ Disjoint T.val A :=
    sides.elim Or.inl (fun h => Or.inr (hd.symm.mono_left h))
  have satB : T.val ⊆ B ∨ Disjoint T.val B :=
    sides.elim (fun h => Or.inr (hd.mono_left h)) Or.inl
  have hA := saturated T A satA
  have hB := saturated T B satB
  have dis : Disjoint (A.image f) (B.image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyA,rfl⟩ := mem_image.mp hx
    have hpre : y ∈ pull f (B.image f) := (mem_pull ..).mpr hy
    rw [show pull f (B.image f) = B from hB] at hpre
    exact disjoint_left.mp hd hyA hpre
  have j := hc.2 _ _ (nA.image f) (nB.image f) (by rw [←image_union,hu]) dis
  have j' := (joined_map ..).mp j
  rw [show pull f (A.image f) = A from hA, show pull f (B.image f) = B from hB] at j'
  exact hj j'

/-- The restriction outside the tube is untouched by a contraction. -/
theorem conn_off_collapse {v : V} (T : RootSets v) (E : Edges V) (B : Finset V)
    (dis : Disjoint T.val B) : ConnectedOn (mapEdges (collapse v T.val) E) B ↔ ConnectedOn E B := by
  let f := collapse v T.val
  have pull_id (C : Finset V) (h : C ⊆ B) : pull f C = C := by
    ext x
    by_cases hxt : x ∈ T.val
    · have hx : x ∉ C := fun hh => disjoint_left.mp dis hxt (h hh)
      have hv : v ∉ C := fun hh => disjoint_left.mp dis T.property (h hh)
      simp [f,collapse,hxt,hx,hv]
    · simp [f,collapse,hxt]
  unfold ConnectedOn
  apply and_congr_right
  intro _
  apply forall_congr'; intro A
  apply forall_congr'; intro C
  apply imp_congr_right; intro _
  apply imp_congr_right; intro _
  apply forall_congr'; intro hu
  apply imp_congr_right; intro _
  rw [joined_map, pull_id A (hu ▸ subset_union_left), pull_id C (hu ▸ subset_union_right)]

omit [Fintype V] in
theorem conn_off_edge {v b : V} (H : Edges V) (B : Finset V) (hv : v ∉ B) :
    ConnectedOn (insert (v,b) H) B ↔ ConnectedOn H B := by
  refine ⟨fun hc => ⟨hc.1,?_⟩,conn_mono (subset_insert ..)⟩
  intro A C hA hC hu hd
  have hvA : v ∉ A := fun hh => hv (hu ▸ mem_union_left C hh)
  have hvC : v ∉ C := fun hh => hv (hu ▸ mem_union_right A hh)
  simpa [joined_insert,Crosses,hvA,hvC] using hc.2 A C hA hC hu hd

end Quotients

section Source
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def divided (f : Finset V → P) (S : Finset V) : P :=
  ∑ p : Finpartition S, (∑ j ∈ range p.parts.card, (X : P)^j) * ∏ B ∈ p.parts, f B

omit [Fintype V] in
theorem divided_spec (f : Finset V → P) (S : Finset V) :
    divided f S * (X-1) = moment f X S - moment f 1 S := by
  classical
  unfold divided moment partitionSum
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.prod_mul_distrib,Finset.prod_const,one_mul]
  rw [mul_right_comm,geom_sum_mul,sub_mul,one_mul]

/-- The literal source recurrence (3.1), with its one-block term moved to
the left. The assignment is zero on disconnected sets used as a block. -/
structure SourceLaw (F : Edges V → Finset V → P) : Prop where
  singleton : ∀ E a, F E {a} = 1
  off : ∀ E S, ¬ConnectedOn E S → F E S = 0
  recurrence : ∀ E S, ConnectedOn E S → 1 < S.card → divided (F E) S = 0

omit [Fintype V] in
theorem SourceLaw.eval {F : Edges V → Finset V → P} (law : SourceLaw F)
    (E : Edges V) (S : Finset V) (hc : ConnectedOn E S) (hn : 1 < S.card) :
    moment (F E) X S = moment (F E) 1 S := by
  have h := divided_spec (F E) S
  rw [law.recurrence E S hc hn, zero_mul] at h
  exact sub_eq_zero.mp h.symm

theorem moment_top (f g : Finset V → P) (z : P) (S : Finset V) (hne : S.Nonempty)
    (h : ∀ B ⊂ S, f B = g B) :
    moment f z S - moment g z S = (f S - g S) * z := by
  classical
  obtain ⟨v,hv⟩ := hne
  let s : RootSets v := ⟨S,hv⟩
  rw [←root_act f z s, ←root_act g z s, act, act, ←sum_sub_distrib, sum_eq_single s]
  · rw [kernel_diag,kernel_diag,sub_mul]
  · intro J _ hne
    by_cases hj : J ≤ s
    · have hj' : J.val ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hj,fun eq => hne (Subtype.ext eq)⟩
      have hr : S \ J.val ⊂ S := sdiff_ssubset hj ⟨v,J.property⟩
      have eqm := moment_congr f g z (S \ J.val) (fun B hB => h B (lt_of_le_of_lt hB hr))
      simp only [kernel,hj,ite_true]
      change f J.val * (z * moment f z (S \ J.val)) - g J.val * (z * moment g z (S \ J.val)) = 0
      rw [h _ hj',eqm,sub_self]
    · simp [kernel,hj]
  · simp

theorem x_sub_one : (X-1 : P) ≠ 0 := by simpa using (X_sub_C_ne_zero (1 : ℤ))

/-- The value depends only on the connectivity of induced subsets. -/
theorem SourceLaw.local_eq {F : Edges V → Finset V → P} (law : SourceLaw F)
    (E H : Edges V) (S : Finset V)
    (agree : ∀ B ⊆ S, ConnectedOn E B ↔ ConnectedOn H B) : F E S = F H S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : ConnectedOn E S
    · have hH := (agree S Subset.rfl).mp hc
      by_cases hn : 1 < S.card
      · have small (B : Finset V) (h : B ⊂ S) : F E B = F H B :=
          ih B h (fun D hd => agree D (hd.trans h.le))
        have t := moment_top (F E) (F H) X S hc.1 small
        have o := moment_top (F E) (F H) 1 S hc.1 small
        rw [law.eval E S hc hn,law.eval H S hH hn,o,mul_one] at t
        apply sub_eq_zero.mp
        have hzero : (F E S - F H S) * (X-1) = 0 := by rw [mul_sub,mul_one,←t,sub_self]
        exact (mul_eq_zero.mp hzero).resolve_right x_sub_one
      · have pos := card_pos.mpr hc.1
        obtain ⟨a,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
        rw [law.singleton,law.singleton]
    · rw [law.off E S hc,law.off H S (fun hh => hc ((agree S Subset.rfl).mpr hh))]

theorem SourceLaw.factor {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (A B : Finset V) (hd : Disjoint A B) (hj : ¬Joined H A B) (z : P) :
    moment (F H) z (A∪B) = moment (F H) z A * moment (F H) z B := by
  apply moment_separated _ _ _ _ hd
  intro D hD _ hx
  have hc : ConnectedOn H D := by by_contra hn; exact hx (law.off H D hn)
  exact conn_one_side hc hD hd hj

noncomputable def coeffTube (H : Edges V) (v b : V) (F : Edges V → Finset V → P)
    (T : RootSets v) : P := by
  classical
  exact if ConnectedOn (insert (v,b) H) T.val ∧ ¬ConnectedOn H T.val
        then -divided (F H) T.val else 0

noncomputable def quotientValue (G : Edges V) (F : Edges V → Finset V → P)
    {v : V} (T : RootSets v) := F (mapEdges (collapse v T.val) G)

omit [Fintype V] in
theorem nonzero_tube (H : Edges V) (v b : V) (F : Edges V → Finset V → P)
    (T : RootSets v) (ha : coeffTube H v b F T ≠ 0) :
    ConnectedOn (insert (v,b) H) T.val ∧ ¬ConnectedOn H T.val := by
  classical
  by_contra hn
  exact ha (by simp [coeffTube,hn])

omit [Fintype V] in
theorem card_shrink {v : V} {T S : RootSets v} (h : T ≤ S) :
    (shrink T S).val.card + T.val.card = S.val.card + 1 := by
  have hv : v ∉ S.val \ T.val := fun hx => (mem_sdiff.mp hx).2 T.property
  have eq := card_sdiff_add_card_eq_card h
  simp only [shrink,card_insert_of_notMem hv]
  omega

/-- Equations (4) and (5) for a finite graph obtained by adding one edge. -/
theorem graph_deletion {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) :
    let G := insert (v,b) H
    let a := coeffTube H v b F
    let q := quotientValue G F (v := v)
    (∀ S : RootSets v, F G S.val = F H S.val + ∑ T, a T * contractRow T (q T) S) ∧
    (∀ (w : P) (S : RootSets v), moment (F G) w S.val = moment (F H) w S.val +
      ∑ T : RootSets v, if T ≤ S then a T * moment (q T) w (shrink T S).val else 0) := by
  classical
  let G := insert (v,b) H
  let a := coeffTube H v b F
  let q := quotientValue G F (v := v)
  let ok (S : RootSets v) := ConnectedOn G S.val ∧ 1 < S.val.card
  apply partition_deletion ok X x_sub_one
  · intro S hn
    by_cases hG : ConnectedOn G S.val
    · have hcard : S.val.card = 1 := by
        have hpos := card_pos.mpr hG.1
        have hsmall : ¬1 < S.val.card := fun h => hn ⟨hG,h⟩
        omega
      obtain ⟨u,hu⟩ := card_eq_one.mp hcard
      rw [hu,law.singleton,law.singleton]
    · rw [law.off G S.val hG, law.off H S.val (fun h => hG (conn_mono (subset_insert ..) h))]
  · intro T S hn hTS
    by_cases ha : a T = 0
    · exact mul_eq_zero_of_left ha _
    · obtain ⟨ht,hOld⟩ := nonzero_tube H v b F T ha
      have large : T.val.card ≠ 1 := by
        rintro h
        obtain ⟨u,hu⟩ := card_eq_one.mp h
        exact hOld (hu ▸ conn_single H u)
      have pos := card_pos.mpr ht.1
      have leCard := card_le_card hTS
      have hs : ¬ConnectedOn G S.val := fun hh => hn ⟨hh,by omega⟩
      have hq := law.off (mapEdges (collapse v T.val) G) _ (fun hc => hs ((conn_shrink T S G hTS ht).mp hc))
      exact mul_eq_zero_of_right _ hq
  · intro B hv
    apply law.local_eq
    intro D hD; exact conn_off_edge H D (fun h => hv (hD h))
  · intro T D hd
    apply law.local_eq
    intro C hC
    have hdis : Disjoint T.val C := hd.symm.mono_right hC
    exact (conn_off_collapse T G C hdis).trans (conn_off_edge H C (disjoint_left.mp hdis T.property))
  · intro S hs
    exact law.eval G S.val hs.1 hs.2
  · intro S hs
    by_cases hH : ConnectedOn H S.val
    · simp [coeffTube,hH,law.eval H S.val hH hs.2]
    · have hg : ConnectedOn (insert (v,b) H) S.val := hs.1
      simp [coeffTube,hg,hH,neg_mul,divided_spec]
  · intro T S hs lt ha
    have hT := (nonzero_tube H v b F T ha).1
    have hc := (conn_shrink T S G lt.le hT).mpr hs.1
    have eq := card_shrink lt.le
    have ltcard : T.val.card < S.val.card := card_lt_card (show T.val ⊂ S.val from lt)
    exact law.eval _ _ hc (by omega)
  · intro T
    exact law.singleton _ _

end Source

end BondGamma
