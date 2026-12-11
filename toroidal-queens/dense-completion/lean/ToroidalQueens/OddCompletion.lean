module
public import ToroidalQueens.PlanarCompletion
public import ToroidalQueens.ThinSlice
public import ToroidalQueens.Propagation

@[expose] public section
namespace ToroidalQueens
variable {k n : ℕ} [NeZero n]

omit [NeZero n] in
theorem Aligned.symm {d} {p q : Board d n} (h : Aligned p q) : Aligned q p := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun j => ?_⟩
  rcases ht j with e|e|e
  · exact Or.inl e.symm
  · right; right; linear_combination -e
  · right; left; linear_combination -e

theorem addable_of_missing {S : Finset (Board (k+1) n)} {i a} {p : Board k n}
    (empty : ∀ q ∈ slice S i a, ¬Aligned q p)
    (missing : ∀ v : Board k n, Signed v → p ∉ S.image (view i a v)) :
    ∀ q ∈ S, ¬Aligned q (plug i a p) := by
  classical
  intro q hq hal
  by_cases same : q i=a
  · apply empty (drop i q) (mem_slice.mpr (by rw [←same,plug_drop]; exact hq))
    obtain ⟨t,ht⟩ := hal
    exact ⟨t, fun j => by simpa [drop] using ht (i.succAbove j)⟩
  rcases aligned_iff_line.mp hal with eq|⟨w,hw,t,ht⟩
  · exact same (by simp [eq])
  have ei := ht i
  simp only [plug_at] at ei
  have ej (j) := ht (i.succAbove j)
  simp only [plug_other] at ej
  rcases hw.2 i with z|one|neg
  · exact same (by simpa [z] using ei)
  · apply missing (drop i w) (fun j => hw.2 (i.succAbove j))
    refine Finset.mem_image.mpr ⟨q,hq,funext fun j => ?_⟩
    simp [view,drop,ej,ei,one]
  · let v : Board k n := fun j => -w (i.succAbove j)
    have signed : Signed v := by
      intro j
      rcases hw.2 (i.succAbove j) with e|e|e <;> simp [v,e]
    apply missing v signed
    refine Finset.mem_image.mpr ⟨q,hq,funext fun j => ?_⟩
    simp [view,v,ej,ei,neg]

omit [NeZero n] in
theorem insert_indep {d} {S : Finset (Board d n)} {p} (hs : IsQueenIndep S)
    (he : ∀ q ∈ S, ¬Aligned q p) : IsQueenIndep (insert p S) := by
  intro x hx y hy al
  obtain ex|memx := Finset.mem_insert.mp hx
  · subst x
    obtain ey|memy := Finset.mem_insert.mp hy
    · exact ey.symm
    · exact (he _ memy al.symm).elim
  · obtain ey|memy := Finset.mem_insert.mp hy
    · subst y
      exact (he _ memx al).elim
    · exact hs memx memy al

private theorem full_slice {T : Finset (Board (k+2) n)} (hf : IsFull T) (i a) :
    IsFull (slice T i a) := by
  have e := mass_sum hf.1 i
  have card : T.card=n^(k+1) := hf.2
  rw [card,Nat.sub_self] at e
  have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e a (Finset.mem_univ _)
  have bound := card_le_capacity (slice_indep hf.1 i a)
  exact ⟨slice_indep hf.1 i a,by change _ = n^k; unfold mass at hm; omega⟩

/-- In dimension k+2, every odd-side placement with fewer than 2^(k+1) holes
has exactly one full extension. -/
theorem odd_exp_completion (hn : Odd n) (k h : ℕ) (S : Finset (Board (k+2) n))
    (hi : IsQueenIndep S) (hc : S.card+h=n^(k+1)) (small : h<2^(k+1)) :
    HasUniqueFullCompletion S := by
  classical
  induction k generalizing h with
  | zero =>
    simp only [Nat.zero_add,pow_one] at hc small
    interval_cases h
    · exact full_unique ⟨hi,by simpa using hc⟩
    · exact odd_plane_one_hole hn hi hc
  | succ k lower =>
    induction h generalizing S with
    | zero => exact full_unique ⟨hi,by simpa using hc⟩
    | succ h again =>
      obtain ⟨i,a,pos,m⟩ := thin_slice hi hc (Nat.succ_pos _)
      have bound := card_le_capacity (slice_indep hi i a)
      have sc : (slice S i a).card + mass S i a = n^(k+1) := by unfold mass; omega
      have ms : mass S i a < 2^(k+1) := by
        rw [pow_succ] at small
        have : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
        omega
      obtain ⟨U,⟨sub,hU⟩,uniq⟩ := lower _ _ (slice_indep hi i a) sc ms
      have hu : U.card=n^(k+1) := hU.2
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(U \ slice S i a).card by
        rw [Finset.card_sdiff_of_subset sub]; omega)
      obtain ⟨pu,ps⟩ := Finset.mem_sdiff.mp hp
      have empty (q) (hq : q∈slice S i a) (al : Aligned q p) : False :=
        ps (hU.1 (sub hq) pu al ▸ hq)
      have he := addable_of_missing empty (fun v hv => transverse_label_missing hn hi i a empty hc small v hv)
      let P := plug i a p
      have outside : P ∉ S := fun h => ps (mem_slice.mpr h)
      have force (T) (st : S ⊆ T) (ht : IsFull T) : P ∈ T := by
        have ssub : slice S i a ⊆ slice T i a := fun _ h => mem_slice.mpr (st (mem_slice.mp h))
        have eq := uniq _ ⟨ssub,full_slice ht i a⟩
        exact mem_slice.mp (eq ▸ pu : p ∈ slice T i a)
      obtain ⟨T,⟨st,ht⟩,only⟩ := again (insert P S) (insert_indep hi he)
        (by rw [Finset.card_insert_of_notMem outside]; omega) (by omega)
      refine ⟨T,⟨(Finset.subset_insert ..).trans st,ht⟩,?_⟩
      rintro V ⟨sv,hv⟩
      exact only V ⟨Finset.insert_subset (force V sv hv) sv,hv⟩

end ToroidalQueens
