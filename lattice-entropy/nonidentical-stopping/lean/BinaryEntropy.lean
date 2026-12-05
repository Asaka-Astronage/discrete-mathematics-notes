import Mathlib
/-- 0 < t ≤ 1/2 で 二値エントロピー h(t) ≥ t(log(1/t) + 1 − t)。 -/
theorem binent_lower (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    t * (Real.log (1 / t) + 1 - t) ≤ -(t * Real.log t + (1 - t) * Real.log (1 - t)) := by
  have htpos : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t) ≤ -t := by
    have h := Real.log_le_sub_one_of_pos htpos
    linarith
  have hmul : (1 - t) * Real.log (1 - t) ≤ (1 - t) * (-t) := by
    exact mul_le_mul_of_nonneg_left hlog (le_of_lt htpos)
  have hmul' : (1 - t) * Real.log (1 - t) ≤ t ^ 2 - t := by
    calc
      (1 - t) * Real.log (1 - t) ≤ (1 - t) * (-t) := hmul
      _ = t ^ 2 - t := by ring
  have hmain : t - t ^ 2 ≤ -((1 - t) * Real.log (1 - t)) := by
    linarith
  calc
    t * (Real.log (1 / t) + 1 - t)
        = -t * Real.log t + t - t ^ 2 := by
          rw [one_div, Real.log_inv]
          ring
    _ ≤ -t * Real.log t - (1 - t) * Real.log (1 - t) := by
          linarith [hmain]
    _ = -(t * Real.log t + (1 - t) * Real.log (1 - t)) := by ring
#print axioms binent_lower
