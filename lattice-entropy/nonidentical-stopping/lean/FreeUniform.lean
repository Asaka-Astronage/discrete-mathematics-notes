import Mathlib

/-- 自由一様模型の k：差 X−X′ が 0 になる確率は 1/N、それ以外の有向差はどれも 1/N²。
    k = H(X−X′) − H(X) = (1 − 1/N) log N を、具体的な和で。 -/
theorem free_k (N : ℕ) (hN : 2 ≤ N) :
    -( (1 / (N:ℝ)) * Real.log (1 / N) + ((N:ℝ)^2 - N) * ((1 / (N:ℝ)^2) * Real.log (1 / (N:ℝ)^2)) )
      - Real.log N = (1 - 1 / (N:ℝ)) * Real.log N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by
    have h : (0:ℕ) < N := lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hN
    exact_mod_cast h
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have hN2ne : ((N:ℝ)^2) ≠ 0 := pow_ne_zero 2 hNne
  have hlog1 : Real.log (1 / (N:ℝ)) = - Real.log (N:ℝ) := by
    rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / (N:ℝ)^2) = - 2 * Real.log (N:ℝ) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [hlog1, hlog2]
  field_simp [hNne, hN2ne]
  ring
#print axioms free_k
