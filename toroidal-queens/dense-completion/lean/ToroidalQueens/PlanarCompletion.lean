module
public import ToroidalQueens.Basic

@[expose] public section
namespace ToroidalQueens

variable {n : ℕ}

def label (j : Fin 4) (p : Board 2 n) : ZMod n :=
  ![p 0, p 1, p 0 + p 1, p 0 - p 1] j

theorem aligned_plane {p q : Board 2 n} :
    Aligned p q ↔ ∃ j, label j p = label j q := by
  constructor
  · rintro ⟨t,h⟩
    rcases h 0 with a|a|a <;> rcases h 1 with b|b|b
    all_goals first
      | exact ⟨0,a⟩
      | exact ⟨1,b⟩
      | exact ⟨2,show p 0+p 1=q 0+q 1 by rw [a,b]; ring1⟩
      | exact ⟨3,show p 0-p 1=q 0-q 1 by rw [a,b]; ring1⟩
  · rintro ⟨j,h⟩
    fin_cases j
    · refine ⟨p 1-q 1, ?_⟩
      intro i
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact Or.inl h
      · right; left; abel
    · refine ⟨p 0-q 0, ?_⟩
      intro i
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · right; left; abel
      · exact Or.inl h
    · change p 0+p 1=q 0+q 1 at h
      refine ⟨p 0-q 0, ?_⟩
      intro i
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · right; left; abel
      · right; right; linear_combination h
    · change p 0-p 1=q 0-q 1 at h
      refine ⟨p 0-q 0, ?_⟩
      intro i
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · right; left; abel
      · right; left; linear_combination -h

theorem indep_plane_iff {S : Finset (Board 2 n)} :
    IsQueenIndep S ↔ ∀ j, Set.InjOn (label (n := n) j) ↑S := by
  constructor
  · intro h j _ ha _ hb e
    exact h ha hb (aligned_plane.mpr ⟨j,e⟩)
  · intro h _ ha _ hb e
    obtain ⟨j,hj⟩ := aligned_plane.mp e
    exact h j ha hb hj

theorem odd_sum (hn : Odd n) [NeZero n] : ∑ x : ZMod n, x = 0 := by
  have e := Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x => x)
  change (∑ x : ZMod n, -x) = ∑ x : ZMod n, x at e
  rw [Finset.sum_neg_distrib] at e
  exact (ZMod.add_self_eq_zero_iff_eq_zero hn).mp (neg_eq_iff_add_eq_zero.mp e)

private theorem missing_label [NeZero n] {S : Finset (Board 2 n)}
    (hs : S.card+1=n) {f : Board 2 n → ZMod n} (hf : Set.InjOn f ↑S) :
    ∃ a, (S.image f)ᶜ = {a} ∧ a + ∑ p ∈ S, f p = ∑ x : ZMod n, x := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (S.image f)ᶜ.card=1 by
    rw [Finset.card_compl,ZMod.card,Finset.card_image_iff.mpr hf]; omega)
  refine ⟨a,ha,?_⟩
  simpa [ha, Finset.sum_image hf] using (S.image f).sum_compl_add_sum id

/-- The unused row and column force the two unused diagonal labels by summation. -/
theorem odd_plane_one_hole [NeZero n] (hn : Odd n) {S : Finset (Board 2 n)}
    (hi : IsQueenIndep S) (hs : S.card+1=n) : HasUniqueFullCompletion S := by
  classical
  have inj := indep_plane_iff.mp hi
  choose a ha hsum using fun j => missing_label hs (inj j)
  simp only [odd_sum hn] at hsum
  let p : Board 2 n := ![a 0,a 1]
  have hp (j) : label j p = a j := by
    have h₀ := hsum 0
    have h₁ := hsum 1
    have h₂ := hsum 2
    have h₃ := hsum 3
    change a 0 + ∑ q ∈ S, q 0 = 0 at h₀
    change a 1 + ∑ q ∈ S, q 1 = 0 at h₁
    change a 2 + ∑ q ∈ S, (q 0 + q 1) = 0 at h₂
    change a 3 + ∑ q ∈ S, (q 0 - q 1) = 0 at h₃
    rw [Finset.sum_add_distrib] at h₂
    rw [Finset.sum_sub_distrib] at h₃
    fin_cases j
    · rfl
    · rfl
    · change a 0 + a 1 = a 2
      linear_combination h₀ + h₁ - h₂
    · change a 0 - a 1 = a 3
      linear_combination h₀ - h₁ - h₃
  have fresh (j) : label j p ∉ S.image (label j) := by
    rw [hp, ← Finset.mem_compl, ha]
    simp
  have outside : p ∉ S := fun h => fresh 0 (Finset.mem_image_of_mem _ h)
  have full : IsFull (insert p S) := by
    refine ⟨indep_plane_iff.mpr fun j => ?_, by simp [outside,hs]⟩
    rw [Finset.coe_insert,Set.injOn_insert outside]
    exact ⟨inj j, fun ⟨q,hq,e⟩ => fresh j (Finset.mem_image.mpr ⟨q,hq,e⟩)⟩
  refine ⟨insert p S, ⟨Finset.subset_insert ..,full⟩, ?_⟩
  rintro T ⟨sub,hT⟩
  have tc : T.card = n := by simpa using hT.2
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (T \ S).card=1 by
    rw [Finset.card_sdiff_of_subset sub,tc]; omega)
  have mem : q ∈ T \ S := by simp [hq]
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp mem
  have each (j) : label j q = a j := by
    apply Finset.mem_singleton.mp
    rw [←ha,Finset.mem_compl]
    rintro he
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp he
    exact qs ((indep_plane_iff.mp hT.1 j (sub hr) qt er) ▸ hr)
  have eqp : q=p := by
    funext i
    fin_cases i
    · exact each 0
    · exact each 1
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_cases h : x ∈ S
    · exact Finset.mem_insert_of_mem h
    · have : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx,h⟩
      rw [hq,Finset.mem_singleton] at this
      simp [this,eqp]
  · rw [hT.2,full.2]

end ToroidalQueens
