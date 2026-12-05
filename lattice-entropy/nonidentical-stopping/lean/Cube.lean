import Mathlib

/-- ギャップの補題の一段：確率ベクトルで Σ μ³ ≤ (max μ)²。 -/
theorem sum_cube_le {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (M : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ μ i) (hM : ∀ i ∈ s, μ i ≤ M) (h1 : ∑ i ∈ s, μ i = 1) :
    ∑ i ∈ s, μ i ^ 3 ≤ M ^ 2 := by
  have hs : s.Nonempty := by
    by_contra h
    have hsum0 : ∑ i ∈ s, μ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact False.elim (h ⟨i, hi⟩)
    linarith
  rcases hs with ⟨i, hi⟩
  have hM_nonneg : 0 ≤ M := le_trans (h0 i hi) (hM i hi)
  have hterm : ∀ j ∈ s, μ j ^ 3 ≤ M ^ 2 * μ j := by
    intro j hj
    have hj0 : 0 ≤ μ j := h0 j hj
    have hjM : μ j ≤ M := hM j hj
    have hsq : μ j ^ 2 ≤ M ^ 2 := by
      have hdiff : 0 ≤ M - μ j := sub_nonneg.mpr hjM
      have hsum : 0 ≤ M + μ j := add_nonneg hM_nonneg hj0
      have hmul : 0 ≤ (M - μ j) * (M + μ j) := mul_nonneg hdiff hsum
      have hsqeq : M ^ 2 - μ j ^ 2 = (M - μ j) * (M + μ j) := by ring
      have hnonneg : 0 ≤ M ^ 2 - μ j ^ 2 := by
        rw [hsqeq]
        exact hmul
      linarith
    calc
      μ j ^ 3 = μ j ^ 2 * μ j := by ring
      _ ≤ M ^ 2 * μ j := mul_le_mul_of_nonneg_right hsq hj0
  calc
    ∑ j ∈ s, μ j ^ 3 ≤ ∑ j ∈ s, M ^ 2 * μ j := by
      exact Finset.sum_le_sum (fun j hj => hterm j hj)
    _ = M ^ 2 * ∑ j ∈ s, μ j := by
      rw [Finset.mul_sum]
    _ = M ^ 2 := by
      rw [h1, mul_one]
#print axioms sum_cube_le
