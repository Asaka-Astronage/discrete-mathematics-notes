import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Order.WellFounded

/-!
The rooted linearization of the connected-partition recurrence.
A label S represents the subset of vertices outside the distinguished vertex.
The entry L(J,S) is the partition sum on S minus J times its root marker.
-/

namespace BondGamma
open Finset Polynomial
open scoped BigOperators

section SetPartitions
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- A root block inside S and an arbitrary partition of its complement. -/
abbrev RootedParts (S : Finset V) (v : V) :=
  (B : {B : Finset V // B ⊆ S ∧ v ∈ B}) × Finpartition (S \ B.val)

def assemble {S : Finset V} {v : V} (p : RootedParts S v) : Finpartition S :=
  p.2.extend (Finset.ne_empty_of_mem p.1.property.2) Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset p.1.property.1)

omit [Fintype V] in
theorem complement_parts {S B : Finset V} (P : Finpartition S) (h : B ∈ P.parts) :
    (P.avoid B).parts = P.parts.erase B := by
  classical
  ext D
  rw [Finpartition.mem_avoid, mem_erase]
  constructor
  · rintro ⟨E, he, hle, rfl⟩
    have hne : E ≠ B := fun eq => hle eq.le
    have dis : Disjoint E B := P.disjoint he h hne
    rwa [Finset.sdiff_eq_self_iff_disjoint.mpr dis, and_iff_right hne]
  · rintro ⟨hne, hD⟩
    have dis : Disjoint D B := P.disjoint hD h hne
    exact ⟨D,hD,fun hle => P.ne_empty hD (dis.eq_bot_of_le hle), by
      exact Finset.sdiff_eq_self_iff_disjoint.mpr dis⟩

omit [Fintype V] in
theorem assemble_root {S : Finset V} {v : V} (p : RootedParts S v) :
    (assemble p).part v = p.1.val :=
  (assemble p).part_eq_of_mem (by simp [assemble]) p.1.property.2

noncomputable def splitRoot {S : Finset V} {v : V} (hv : v ∈ S) :
    RootedParts S v ≃ Finpartition S :=
  Equiv.ofBijective assemble <| by
    constructor
    · rintro ⟨⟨B,hB⟩,P⟩ ⟨⟨D,hD⟩,Q⟩ h
      have eq := congrArg (fun z : Finpartition S => z.part v) h
      rw [assemble_root, assemble_root] at eq
      change B = D at eq
      subst D
      have hparts := congrArg Finpartition.parts h
      change insert B P.parts = insert B Q.parts at hparts
      have hp : B ∉ P.parts := fun hb => (Finset.notMem_sdiff_of_mem_right hB.2) (P.le hb hB.2)
      have hq : B ∉ Q.parts := fun hb => (Finset.notMem_sdiff_of_mem_right hB.2) (Q.le hb hB.2)
      have peq : P = Q := by
        apply Finpartition.ext
        simpa [hp,hq] using congrArg (fun z : Finset (Finset V) => z.erase B) hparts
      subst Q
      rfl
    · intro P
      let B := P.part v
      have hb : B ∈ P.parts := P.part_mem.mpr hv
      refine ⟨⟨⟨B, P.le hb, P.mem_part hv⟩, P.avoid B⟩, ?_⟩
      apply Finpartition.ext
      change insert B (P.avoid B).parts = P.parts
      rw [complement_parts P hb, insert_erase hb]

noncomputable def partitionSum (f : Finset V → R) (S : Finset V) : R :=
  ∑ P : Finpartition S, ∏ B ∈ P.parts, f B

/-- Grouping an ordinary unordered set partition by the block of one vertex. -/
theorem partitionSum_root (f : Finset V → R) {S : Finset V} {v : V} (hv : v ∈ S) :
    partitionSum f S =
      ∑ B : {B : Finset V // B ⊆ S ∧ v ∈ B}, f B.val * partitionSum f (S \ B.val) := by
  classical
  unfold partitionSum
  rw [← (splitRoot hv).sum_comp (fun P => ∏ B ∈ P.parts, f B)]
  change (∑ p : RootedParts S v, ∏ B ∈ (assemble p).parts, f B) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  change (∏ D ∈ insert B.val P.parts, f D) = _
  apply Finset.prod_insert
  exact fun hb => (Finset.notMem_sdiff_of_mem_right B.property.2) (P.le hb B.property.2)

end SetPartitions

section Linearization
variable {ι R : Type*} [Fintype ι] [PartialOrder ι]
variable [CommRing R] [IsDomain R]

/-- The partition sum after grouping according to the block of the root. -/
noncomputable def act (f : ι → R) (L : ι → ι → R) (S : ι) : R :=
  ∑ J, f J * L J S

/-- Upper triangularity follows from containment of the rooted block. -/
def Upper (L : ι → ι → R) : Prop := ∀ J S, ¬ J ≤ S → L J S = 0

/-- Each new connected subset T contributes one row of contracted values. -/
noncomputable def deform (f a : ι → R) (q : ι → ι → R) (S : ι) : R :=
  f S + ∑ T, a T * q T S

omit [PartialOrder ι] [IsDomain R] in
/-- The partition sum is linear in the values of blocks containing a fixed root.
This gives the moment identity for *every* value of the marker. -/
theorem act_deform (f a : ι → R) (q L : ι → ι → R) (S : ι) :
    act (deform f a q) L S = act f L S + ∑ T, a T * act (q T) L S := by
  classical
  simp only [act, deform, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  congr 1
  exact sum_comm

/-- The diagonal of L is t-1. Its nonvanishing forces the source recurrence
to determine the supported block values uniquely. -/
theorem triangular_unique (allowed : ι → Prop) (L : ι → ι → R) (d : R)
    (hL : Upper L) (diag : ∀ S, L S S = d) (hd : d ≠ 0)
    (f g : ι → R)
    (supp : ∀ S, ¬ allowed S → f S = g S)
    (eqOn : ∀ S, allowed S → act f L S = act g L S) : f = g := by
  classical
  funext S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    by_cases hs : allowed S
    · have off (J : ι) (hne : J ≠ S) : (f J - g J) * L J S = 0 := by
        by_cases hj : J ≤ S
        · rw [ih J (lt_of_le_of_ne hj hne), sub_self, zero_mul]
        · rw [hL J S hj, mul_zero]
      have sumzero : ∑ J, (f J - g J) * L J S = 0 := by
        simp only [sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr (eqOn S hs)
      rw [sum_eq_single S (fun J _ hne => off J hne) (by simp), diag S] at sumzero
      exact sub_eq_zero.mp ((mul_eq_zero.mp sumzero).resolve_right hd)
    · exact supp S hs

/-- The deletion/contraction identity. The two polynomial evaluations have
already been subtracted in L. The contraction rows have zero defect off the
diagonal on connected sets. The defect of H at T is -a(T)(t-1). -/
theorem deletion_identity (allowed : ι → Prop) (L : ι → ι → R) (d : R)
    (hL : Upper L) (diag : ∀ S, L S S = d) (hd : d ≠ 0)
    (fG fH a : ι → R) (q : ι → ι → R)
    (outside : ∀ S, ¬ allowed S → fG S = fH S)
    (outsideRow : ∀ T S, ¬ allowed S → a T * q T S = 0)
    (source : ∀ S, allowed S → act fG L S = 0)
    (defect : ∀ S, allowed S → act fH L S + a S * d = 0)
    (contract : ∀ T S, allowed S → T ≠ S → a T * act (q T) L S = 0)
    (singleton : ∀ S, a S * act (q S) L S = a S * d) :
    fG = deform fH a q := by
  classical
  apply triangular_unique allowed L d hL diag hd
  · intro S hs
    simp [deform, outside S hs, outsideRow _ S hs]
  · intro S hs
    rw [source S hs, act_deform,
      sum_eq_single S (fun T _ ht => contract T S hs ht) (by simp), singleton]
    exact (defect S hs).symm

end Linearization
section RootedSums
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

abbrev RootSets (v : V) := {S : Finset V // v ∈ S}
noncomputable def moment (f : Finset V → R) (z : R) (S : Finset V) : R :=
  partitionSum (fun B => z * f B) S

omit [Fintype V] in
theorem moment_congr (f g : Finset V → R) (z : R) (S : Finset V)
    (h : ∀ B ⊆ S, f B = g B) : moment f z S = moment g z S := by
  classical
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.prod_congr rfl
  intro B hB
  exact congrArg (fun a => z*a) (h B (P.le hB))

noncomputable def kernel {v : V} (f : Finset V → R) (z : R) (J S : RootSets v) : R :=
  if J ≤ S then z * moment f z (S.val \ J.val) else 0

omit [Fintype V] in
theorem kernel_off {v : V} (f g : Finset V → R) (z : R)
    (h : ∀ B, v ∉ B → f B = g B) : kernel (v := v) f z = kernel g z := by
  classical
  funext J S
  unfold kernel
  split_ifs <;> try rfl
  congr 1
  apply moment_congr
  intro B hb
  exact h B (fun hv => (mem_sdiff.mp (hb hv)).2 J.property)

omit [Fintype V] in
theorem moment_empty (f : Finset V → R) (z : R) : moment f z ∅ = 1 := by
  classical
  let instU : Unique (Finpartition (∅ : Finset V)) := inferInstanceAs (Unique (Finpartition (⊥ : Finset V)))
  rw [moment, partitionSum, Fintype.sum_unique]
  have empty : (default : Finpartition (∅ : Finset V)).parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  simp only [empty, Finset.prod_empty]

theorem kernel_diag {v : V} (f : Finset V → R) (z : R) (S : RootSets v) :
    kernel f z S S = z := by simp [kernel,moment_empty]

/-- The actual set-partition sum is the rooted linear operator used above. -/
theorem root_act {v : V} (f : Finset V → R) (z : R) (S : RootSets v) :
    act (fun J : RootSets v => f J.val) (kernel f z) S = moment f z S.val := by
  classical
  let blocks := (Finset.univ : Finset (RootSets v)).filter (· ≤ S)
  let eqv : blocks ≃ {B : Finset V // B ⊆ S.val ∧ v ∈ B} :=
    { toFun := fun J => ⟨J.val.val, (Finset.mem_filter.mp J.property).2, J.val.property⟩
      invFun := fun B => ⟨⟨B.val,B.property.2⟩, Finset.mem_filter.mpr ⟨mem_univ _,B.property.1⟩⟩
      left_inv := by intro _; rfl
      right_inv := by intro _; rfl }
  rw [moment, partitionSum_root _ S.property, ← eqv.sum_comp]
  unfold act kernel
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  change (∑ J ∈ blocks, f J.val * (z * moment f z (S.val \ J.val))) = _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro J _
  change f J.val.val * (z * moment f z (S.val \ J.val.val)) =
    z * f J.val.val * moment f z (S.val \ J.val.val)
  ring

/-- Keep the old root as representative of a contracted connected set. -/
def shrink {v : V} (T S : RootSets v) : RootSets v :=
  ⟨insert v (S.val \ T.val), mem_insert_self ..⟩

noncomputable def contractRow {v : V} (T : RootSets v) (q : Finset V → R) (J : RootSets v) : R :=
  if T ≤ J then q (shrink T J).val else 0

def shrink_interval {v : V} {T S : RootSets v} (hTS : T ≤ S) :
    {J : RootSets v // T ≤ J ∧ J ≤ S} ≃
    {B : Finset V // B ⊆ (shrink T S).val ∧ v ∈ B} := by
  classical
  refine
    { toFun := fun J => ⟨(shrink T J.val).val, ?_, mem_insert_self ..⟩
      invFun := fun B => ⟨⟨T.val ∪ B.val, mem_union_left _ T.property⟩, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact Finset.insert_subset_insert v (Finset.sdiff_subset_sdiff_left T.val J.property.2)
  · exact subset_union_left
  · apply union_subset hTS
    exact B.property.1.trans (insert_subset_iff.mpr ⟨S.property, sdiff_subset⟩)
  · intro J
    apply Subtype.ext
    apply Subtype.ext
    change T.val ∪ insert v (J.val.val \ T.val) = J.val.val
    ext x
    have h := J.property.1
    change T.val ⊆ J.val.val at h
    simp only [mem_union,mem_insert,mem_sdiff]
    have hr := J.val.property
    grind
  · intro B
    apply Subtype.ext
    change insert v ((T.val ∪ B.val) \ T.val) = B.val
    ext x
    have h := B.property.1
    change B.val ⊆ insert v (S.val \ T.val) at h
    have hv := B.property.2
    simp only [mem_insert,mem_sdiff,mem_union]
    grind

/-- This is the contraction bijection in step 3 of the paper proof. -/
theorem contraction_act {v : V} (T S : RootSets v) (q off : Finset V → R) (z : R)
    (hTS : T ≤ S) (hoff : ∀ B, Disjoint B T.val → q B = off B) :
    act (contractRow T q) (kernel off z) S = moment q z (shrink T S).val := by
  classical
  let blocks := (Finset.univ : Finset (RootSets v)).filter (fun J => T ≤ J ∧ J ≤ S)
  let eqv : blocks ≃ {B : Finset V // B ⊆ (shrink T S).val ∧ v ∈ B} :=
    (Equiv.subtypeEquivRight (fun J => Finset.mem_filter.trans (and_iff_right (mem_univ J)))).trans
       (shrink_interval hTS)
  rw [moment, partitionSum_root _ (shrink T S).property, ← eqv.sum_comp]
  unfold act kernel contractRow
  have iteprod (J : RootSets v) :
      (if T ≤ J then q (shrink T J).val else 0) *
      (if J ≤ S then z * moment off z (S.val \ J.val) else 0) =
      if T ≤ J ∧ J ≤ S then q (shrink T J).val * (z * moment off z (S.val \ J.val)) else 0 := by
    split_ifs <;> simp_all
  simp_rw [iteprod]
  rw [← Finset.sum_filter]
  change (∑ J ∈ blocks, q (shrink T J).val * (z * moment off z (S.val \ J.val))) = _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro J _
  have hJ : T ≤ J.val ∧ J.val ≤ S := (mem_filter.mp J.property).2
  have hrest : (shrink T S).val \ (shrink T J.val).val = S.val \ J.val.val := by
    ext x
    change (x ∈ insert v (S.val \ T.val) \ insert v (J.val.val \ T.val)) ↔ _
    have hsub : T.val ⊆ J.val.val := hJ.1
    have hvJ := J.val.property
    simp only [mem_sdiff,mem_insert]
    grind
  change q (shrink T J.val).val * (z * moment off z (S.val \ J.val.val)) =
    z * q (shrink T J.val).val * moment q z ((shrink T S).val \ (shrink T J.val).val)
  rw [hrest]
  have heq : moment q z (S.val \ J.val.val) = moment off z (S.val \ J.val.val) := by
    apply moment_congr
    intro B hB
    exact hoff B (Finset.disjoint_left.mpr fun x hx ht =>
      (mem_sdiff.mp (hB hx)).2 (hJ.1 ht))
  rw [heq]
  ring

noncomputable def defectKernel {v : V} (off : Finset V → R) (z : R) (J S : RootSets v) :
    R := kernel off z J S - kernel off 1 J S

theorem act_defect {v : V} (f : RootSets v → R) (off : Finset V → R) (z : R)
    (S : RootSets v) : act f (defectKernel off z) S =
      act f (kernel off z) S - act f (kernel off 1) S := by
  simp only [act, defectKernel, mul_sub, sum_sub_distrib]

theorem act_outside {v : V} (T S : RootSets v) (q off : Finset V → R) (z : R)
    (h : ¬T ≤ S) : act (contractRow T q) (kernel off z) S = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : T ≤ J
  · have hn : ¬J ≤ S := fun hx => h (hJ.trans hx)
    simp [kernel, hn]
  · simp [contractRow, hJ]

/-- Equations (4) and (5) for genuine unordered-partition sums.

The input conditions are local: the source evaluation identity on connected
sets, its known defect for the old graph, the same source identity on strict
contractions, and agreement of induced graphs off the contracted block.
No deletion/contraction identity for smaller graphs is assumed. -/
theorem partition_deletion [IsDomain R] {v : V}
    (ok : RootSets v → Prop) (z : R) (hz : z - 1 ≠ 0)
    (fG fH : Finset V → R) (a : RootSets v → R) (q : RootSets v → Finset V → R)
    (outside : ∀ S : RootSets v, ¬ok S → fG S.val = fH S.val)
    (outsideQ : ∀ T S : RootSets v, ¬ok S → T ≤ S → a T * q T (shrink T S).val = 0)
    (unmarked : ∀ B, v ∉ B → fG B = fH B)
    (offT : ∀ T B, Disjoint B T.val → q T B = fH B)
    (source : ∀ S : RootSets v, ok S → moment fG z S.val = moment fG 1 S.val)
    (old : ∀ S : RootSets v, ok S →
      moment fH z S.val - moment fH 1 S.val + a S * (z-1) = 0)
    (quot : ∀ T S : RootSets v, ok S → T < S → a T ≠ 0 →
      moment (q T) z (shrink T S).val = moment (q T) 1 (shrink T S).val)
    (unitQ : ∀ T, q T {v} = 1) :
    (∀ S : RootSets v, fG S.val =
      fH S.val + ∑ T, a T * contractRow T (q T) S) ∧
    (∀ (w : R) (S : RootSets v), moment fG w S.val = moment fH w S.val +
      ∑ T : RootSets v, if T ≤ S then a T * moment (q T) w (shrink T S).val else 0) := by
  classical
  let L := defectKernel (v := v) fH z
  have eq : (fun S : RootSets v => fG S.val) =
      deform (fun S : RootSets v => fH S.val) a (fun T => contractRow T (q T)) := by
    refine deletion_identity ok L (z-1) ?_ ?_ hz _ _ _ _ outside ?_ ?_ ?_ ?_ ?_
    · intro J S hj
      simp [L,defectKernel,kernel,hj]
    · intro S
      simp [L,defectKernel,kernel_diag]
    · intro T S hs
      by_cases h : T ≤ S
      · simpa [contractRow,h] using outsideQ T S hs h
      · simp [contractRow,h]
    · intro S hs
      rw [act_defect, ←kernel_off fG fH z unmarked, ←kernel_off fG fH 1 unmarked,
        root_act, root_act, source S hs, sub_self]
    · intro S hs
      rw [act_defect, root_act,root_act]
      exact old S hs
    · intro T S hs hne
      rw [act_defect]
      by_cases h : T ≤ S
      · by_cases ha : a T = 0
        · simp [ha]
        · rw [contraction_act T S _ _ _ h (offT T),contraction_act T S _ _ _ h (offT T),
            quot T S hs (lt_of_le_of_ne h hne) ha,sub_self,mul_zero]
      · rw [act_outside _ _ _ _ _ h, act_outside _ _ _ _ _ h, sub_self, mul_zero]
    · intro S
      have diag (w : R) : act (contractRow S (q S)) (kernel fH w) S = w := by
        unfold act
        rw [Finset.sum_eq_single S]
        · simp [contractRow,shrink,unitQ,kernel_diag]
        · intro J _ hne
          by_cases h : S ≤ J
          · have h' : ¬J ≤ S := fun hj => hne (le_antisymm hj h)
            simp [kernel,h']
          · simp [contractRow,h]
        · simp
      rw [act_defect,diag,diag]
  refine ⟨fun S => congrFun eq S, ?_⟩
  intro w S
  rw [← root_act, kernel_off fG fH w unmarked, eq, act_deform, root_act]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : T ≤ S
  · rw [ite_eq_left h, contraction_act T S _ _ _ h (offT T)]
  · rw [ite_eq_right h, act_outside _ _ _ _ _ h, mul_zero]

/-- If every nonzero block is contained in one side, the full partition
sum factors, including at both evaluations of the source recurrence. -/
theorem moment_separated (f : Finset V → R) (z : R) (A B : Finset V)
    (dis : Disjoint A B)
    (separated : ∀ D ⊆ A ∪ B, D.Nonempty → f D ≠ 0 → D ⊆ A ∨ D ⊆ B) :
    moment f z (A ∪ B) = moment f z A * moment f z B := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain hA | ⟨v,hv⟩ := A.eq_empty_or_nonempty
    · simp [hA,moment_empty]
    let a : RootSets v := ⟨A,hv⟩
    let s : RootSets v := ⟨A ∪ B,mem_union_left _ hv⟩
    rw [← root_act f z s, ← root_act f z a]
    unfold act
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J _
    by_cases hJ : J.val ⊆ A
    · have hJs : J ≤ s := hJ.trans subset_union_left
      have hJa : J ≤ a := hJ
      have hsmall : A \ J.val ⊂ A := sdiff_ssubset hJ ⟨v,J.property⟩
      have cut : (A ∪ B) \ J.val = (A \ J.val) ∪ B := by
        ext x
        have hdis := Finset.disjoint_left.mp dis
        simp only [mem_sdiff,mem_union]
        grind
      have hsep : ∀ D ⊆ (A \ J.val) ∪ B, D.Nonempty → f D ≠ 0 →
          D ⊆ A \ J.val ∨ D ⊆ B := by
        intro D hD hne hn
        rcases separated D (hD.trans (union_subset (sdiff_subset.trans subset_union_left) subset_union_right)) hne hn with h | h
        · left
          intro x hx
          have hc := mem_union.mp (hD hx)
          exact hc.elim id (fun hb => ((Finset.disjoint_left.mp dis (h hx)) hb).elim)
        · exact Or.inr h
      have hrec := ih (A \ J.val) hsmall (dis.mono_left sdiff_subset) hsep
      simp only [kernel,hJs,hJa,ite_true]
      change f J.val * (z * moment f z ((A ∪ B) \ J.val)) =
        f J.val * (z * moment f z (A \ J.val)) * moment f z B
      rw [cut,hrec]
      ring
    · have hJa : ¬J ≤ a := hJ
      by_cases hJs : J ≤ s
      · have zero : f J.val = 0 := by
          by_contra hn
          rcases separated J.val hJs ⟨v,J.property⟩ hn with h | h
          · exact hJ h
          · exact Finset.disjoint_left.mp dis hv (h J.property)
        simp [zero]
      · simp [kernel,hJs,hJa]

theorem moment_singleton (f : Finset V → R) (z : R) (v : V) :
    moment f z {v} = z * f {v} := by
  classical
  let S : RootSets v := ⟨{v},mem_singleton_self v⟩
  rw [← root_act f z S]
  unfold act
  rw [Finset.sum_eq_single S]
  · rw [kernel_diag]; ring
  · intro J _ hne
    have hn : ¬J ≤ S := fun h => hne (Subtype.ext (le_antisymm h
      (show S.val ⊆ J.val from singleton_subset_iff.mpr J.property)))
    simp [kernel,hn]
  · simp

end RootedSums

section Cone
abbrev P := Polynomial ℤ

/-- The nonnegative integer span of the stated gamma basis in fixed rank.
At rank d, the atom parameters satisfy 2*j+k = d. Repetition is its
nonnegative integer multiplicity. -/
inductive Gamma : ℕ → P → Prop
  | zero (d : ℕ) : Gamma d 0
  | atom (j k : ℕ) : Gamma (2*j+k) (X^j*(1+X)^k)
  | add {d : ℕ} {a b : P} : Gamma d a → Gamma d b → Gamma d (a+b)

theorem Gamma.one : Gamma 0 1 := by simpa using Gamma.atom 0 0
theorem Gamma.onePlus : Gamma 1 (1+X) := by simpa using Gamma.atom 0 1
theorem Gamma.variable : Gamma 2 X := by simpa using Gamma.atom 1 0

theorem Gamma.mul {i j : ℕ} {p q : P} (hp : Gamma i p) (hq : Gamma j q) :
    Gamma (i+j) (p*q) := by
  induction hp with
  | zero d => simpa using Gamma.zero (d+j)
  | @atom a b =>
    induction hq with
    | zero d => simpa using Gamma.zero (2*a+b+d)
    | atom c d =>
      convert Gamma.atom (a+c) (b+d) using 1
      · omega
      · simp only [pow_add]; ring
    | add _ _ ih1 ih2 => simpa only [mul_add] using Gamma.add ih1 ih2
  | add _ _ ih1 ih2 => simpa only [add_mul] using Gamma.add ih1 ih2

theorem Gamma.finiteSum {α : Type*} (s : Finset α) (f : α → P) (d : ℕ)
    (h : ∀ i ∈ s, Gamma d (f i)) : Gamma d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gamma.zero d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Gamma.add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Telescoping the products of the signed connected-component polynomials. -/
theorem Gamma.productDifference (data : List (ℕ × P × P))
    (h : ∀ entry ∈ data, Gamma entry.1 entry.2.1 ∧ Gamma entry.1 entry.2.2 ∧
                           Gamma entry.1 (entry.2.1-entry.2.2)) :
    let d := (data.map Prod.fst).sum
    let p := (data.map fun x => x.2.1).prod
    let q := (data.map fun x => x.2.2).prod
    Gamma d p ∧ Gamma d q ∧ Gamma d (p-q) := by
  induction data with
  | nil => simpa using And.intro Gamma.one (And.intro Gamma.one (Gamma.zero 0))
  | cons a l ih =>
    obtain ⟨hp,hq,hd⟩ := h a (List.mem_cons_self ..)
    obtain ⟨hP,hQ,hD⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    dsimp only
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    refine ⟨hp.mul hP,hq.mul hQ,?_⟩
    convert (hd.mul hP).add (hq.mul hD) using 1
    ring

end Cone

end BondGamma
