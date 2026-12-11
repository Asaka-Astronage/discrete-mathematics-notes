module
public import ToroidalQueens.ThinSlice

@[expose] public section
namespace ToroidalQueens
open Finset
variable {k n : ℕ} [NeZero n]

theorem slice_fiber_card (S : Finset (Board (k+1) n)) (i : Fin (k+1)) (a : ZMod n) :
    (slice S i a).card=(S.filter fun q => q i=a).card := by
  apply card_bij (fun q _ => plug i a q)
  · exact fun _ h => mem_filter.mpr ⟨mem_slice.mp h,plug_at ..⟩
  · intro x _ y _ e; exact funext fun j => by simpa using congrFun e (i.succAbove j)
  · intro x hx; obtain ⟨h,e⟩ := mem_filter.mp hx; subst a
    exact ⟨drop i x,mem_slice.mpr (by simpa using h),plug_drop ..⟩

theorem axial_mass {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S)
    (i : Fin (k+2)) (j : Fin (k+1)) (a : ZMod n) :
    (((S.image (drop i))ᶜ).filter fun q => q j=a).card=mass S (i.succAbove j) a := by
  classical
  let L := univ.filter fun q : Board (k+1) n => q j=a
  have cap : L.card=n^k := by
    rw [←slice_fiber_card univ j a]
    simp [slice,Board,ZMod.card]
  let I := (S.image (drop i)).filter fun q => q j=a
  have sub : I ⊆ L := fun q h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have eq : (((S.image (drop i))ᶜ).filter fun q => q j=a)=L \ I := by
    ext q; simp [L,I]; tauto
  have occ : I.card=(slice S (i.succAbove j) a).card := by
    rw [slice_fiber_card]
    simp only [I,filter_image,drop]
    exact card_image_iff.mpr ((drop_injOn hi i).mono (filter_subset ..))
  rw [eq,card_sdiff_of_subset sub,cap,occ,mass]

noncomputable def smallSum (S : Finset (Board (k+2) n)) (i : Fin (k+2)) (K : ℕ) :=
  ∑ a : ZMod n, if mass S i a<K then mass S i a else 0

theorem heavy_box {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S) {h K l : ℕ}
    (hc : S.card+h=n^(k+1)) (low : h<3*K) (few : ∀ i,smallSum S i K ≤ l) :
    h ≤ 2^(k+1)+(k+1)*l := by
  classical
  let i : Fin (k+2) := 0
  let B := (S.image (drop i))ᶜ
  have size : B.card=h := by simp [B,card_compl,card_image_iff.mpr (drop_injOn hi i),Board,ZMod.card]; omega
  let D (j : Fin (k+1)) := univ.filter fun a => K ≤ mass S (i.succAbove j) a
  have two (j) : (D j).card ≤ 2 := by
    have e := mass_sum hi (i.succAbove j)
    have b := calc
      (D j).card*K = ∑ _a∈D j,K := by simp
      _ ≤ ∑ a∈D j,mass S (i.succAbove j) a := sum_le_sum fun a ha => (mem_filter.mp ha).2
      _ ≤ _ := sum_le_sum_of_subset (Finset.subset_univ _)
    by_contra! no
    have := Nat.mul_le_mul_right K no
    omega
  let E (j : Fin (k+1)) := B.filter fun q => q j ∉ D j
  have ec (j) : (E j).card ≤ l := by
    apply le_trans _ (few (i.succAbove j))
    rw [card_eq_sum_card_fiberwise (s := E j) (t := univ) (f := fun q => q j) (fun _ _ => mem_univ _)]
    apply sum_le_sum
    intro a _
    by_cases h : K ≤ mass S (i.succAbove j) a
    · simp only [ite_eq_right (Nat.not_lt_of_ge h)]
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨he,e⟩ := mem_filter.mp hq
      exact (mem_filter.mp he).2 (mem_filter.mpr ⟨mem_univ _,e ▸ h⟩)
    · rw [ite_eq_left (Nat.lt_of_not_ge h),←axial_mass hi i j a]
      exact card_le_card (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
  have sub : B ⊆ Fintype.piFinset D ∪ univ.biUnion E := by
    intro q hq
    by_cases h : ∀ j,q j∈D j
    · exact mem_union_left _ (Fintype.mem_piFinset.mpr h)
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hq,hj⟩⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  have box := Finset.prod_le_prod (s := univ) (fun j _ => two j)
  rw [←Fintype.card_piFinset] at box
  have ex := (card_biUnion_le (s := univ) (t := E)).trans (sum_le_sum (fun j _ => ec j))
  simp only [size] at b
  rw [Fintype.card_piFinset] at b
  simp at box ex
  omega

end ToroidalQueens
