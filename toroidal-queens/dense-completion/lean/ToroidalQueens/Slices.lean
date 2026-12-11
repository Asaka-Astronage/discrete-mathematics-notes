module
public import ToroidalQueens.Basic

@[expose] public section
namespace ToroidalQueens

variable {k n : ℕ}

def plug (i : Fin (k+1)) (a : ZMod n) (p : Board k n) : Board (k+1) n :=
  i.insertNth (α := fun _ => ZMod n) a p

def drop (i : Fin (k+1)) (q : Board (k+1) n) : Board k n := fun j => q (i.succAbove j)

@[simp] theorem plug_at (i : Fin (k+1)) (a : ZMod n) (p : Board k n) :
    plug i a p i = a := Fin.insertNth_apply_same .. 

@[simp] theorem plug_other (i : Fin (k+1)) (a : ZMod n) (p : Board k n) (j) :
    plug i a p (i.succAbove j) = p j := Fin.insertNth_apply_succAbove .. 

@[simp] theorem plug_drop (i : Fin (k+1)) (p : Board (k+1) n) :
    plug i (p i) (drop i p) = p := Fin.insertNth_self_removeNth .. 

theorem drop_injOn {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S) (i : Fin (k+1)) :
    Set.InjOn (drop (n := n) i) ↑S := by
  intro p hp q hq e
  apply hi hp hq
  refine ⟨p i-q i,(Fin.forall_iff_succAbove i).mpr ⟨Or.inr (Or.inl (by ring)),?_⟩⟩
  exact fun j => Or.inl (congrFun e j)

theorem card_le_capacity [NeZero n] {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S) :
    S.card ≤ n^k := by
  classical
  rw [←Finset.card_image_iff.mpr (drop_injOn hi 0)]
  simpa [Board,ZMod.card] using (S.image (drop 0)).card_le_univ

noncomputable def slice [NeZero n] (S : Finset (Board (k+1) n)) (i : Fin (k+1)) (a : ZMod n) :
    Finset (Board k n) := Finset.univ.filter fun p => plug i a p ∈ S

@[simp] theorem mem_slice [NeZero n] {S : Finset (Board (k+1) n)} {i a p} :
    p ∈ slice S i a ↔ plug i a p ∈ S := by simp [slice]

theorem slice_indep [NeZero n] {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S) (i a) :
    IsQueenIndep (slice S i a) := by
  intro p hp q hq h
  obtain ⟨t,ht⟩ := h
  have e := hi (mem_slice.mp hp) (mem_slice.mp hq)
    (show Aligned (plug i a p) (plug i a q) from
     ⟨t,(Fin.forall_iff_succAbove i).mpr ⟨Or.inl (by simp),fun j => by simpa using ht j⟩⟩)
  exact funext fun j => by simpa using congrFun e (i.succAbove j)

theorem sum_slice_card [NeZero n] (S : Finset (Board (k+1) n)) (i : Fin (k+1)) :
    ∑ a, (slice S i a).card = S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := fun p => p i)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.card_bij (fun p _ => plug i a p)
  · exact fun p hp => Finset.mem_filter.mpr ⟨mem_slice.mp hp,by simp⟩
  · intro p _ q _ e
    exact funext fun j => by simpa using congrFun e (i.succAbove j)
  · intro p hp
    obtain ⟨hp,e⟩ := Finset.mem_filter.mp hp
    subst a
    exact ⟨drop i p,mem_slice.mpr (by simpa using hp),plug_drop ..⟩

/-- Lift any uniform bound on r-dimensional boards through successive coordinate slices. -/
theorem lift_slice_bound [NeZero n] {r B : ℕ}
    (bound : ∀ S : Finset (Board r n), IsQueenIndep S → S.card ≤ B)
    (k : ℕ) (S : Finset (Board (r+k) n)) (hi : IsQueenIndep S) : S.card ≤ B*n^k := by
  induction k with
  | zero => simpa using bound S hi
  | succ k ih =>
    rw [←sum_slice_card S 0]
    calc
      _ ≤ ∑ _ : ZMod n, B*n^k := Finset.sum_le_sum fun a _ => ih _ (slice_indep hi 0 a)
      _ = _ := by simp [ZMod.card,pow_succ]; ring

end ToroidalQueens
