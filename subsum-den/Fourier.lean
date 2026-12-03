import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Fourier inversion for the tilted discrete second difference in PROOF.md.
This file does not assume a probability model or a local limit theorem. -/

open Real Finset MeasureTheory intervalIntegral
open scoped BigOperators

namespace SubsumFourier

noncomputable def centeredCos (s : Finset ℤ) (b : ℤ → ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ s, b k * cos (((k-j : ℤ) : ℝ)*t)

private theorem integral_cos_integer (k : ℤ) :
    (∫ t in 0..π, cos ((k : ℝ)*t)) = if k=0 then π else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [integral_comp_mul_left _ (Int.cast_ne_zero.mpr h), integral_cos]
    simp [h, Real.sin_int_mul_pi]

private theorem continuous_centered (s : Finset ℤ) (b : ℤ → ℝ) (j : ℤ) :
    Continuous (centeredCos s b j) := by
  unfold centeredCos
  fun_prop

theorem centered_integral (s : Finset ℤ) (b : ℤ → ℝ) (j : ℤ) (hj : j ∈ s) :
    (∫ t in 0..π, centeredCos s b j t) = b j * π := by
  unfold centeredCos
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cos_integer]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj; simp [sub_ne_zero.mpr hkj]
    · simp [hj]
  · intro i _; exact (by fun_prop : Continuous (fun t : ℝ ↦ b i * cos (((i-j : ℤ) : ℝ)*t))).intervalIntegrable ..

private theorem shift_identity (s : Finset ℤ) (b : ℤ → ℝ) (j : ℤ) (t : ℝ) :
    2*(1-cos t)*centeredCos s b j t =
      2*centeredCos s b j t - centeredCos s b (j-1) t - centeredCos s b (j+1) t := by
  simp only [centeredCos, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have hm : ((k-(j-1) : ℤ) : ℝ)*t = ((k-j : ℤ) : ℝ)*t+t := by push_cast; ring
  have hp : ((k-(j+1) : ℤ) : ℝ)*t = ((k-j : ℤ) : ℝ)*t-t := by push_cast; ring
  rw [hm, hp, Real.cos_add, Real.cos_sub]
  ring

/-- Formula (3), without the harmless positive normalization of the weights. -/
theorem second_difference_integral (s : Finset ℤ) (b : ℤ → ℝ) (j : ℤ)
    (hl : j-1 ∈ s) (hm : j ∈ s) (hr : j+1 ∈ s) :
    (∫ t in 0..π, 2*(1-cos t)*centeredCos s b j t) =
      π * (2*b j-b (j-1)-b (j+1)) := by
  simp_rw [shift_identity]
  have hc := continuous_centered s b
  have htwo : Continuous (fun t ↦ 2*centeredCos s b j t) :=
    continuous_const.mul (hc j)
  have hleft : Continuous (fun t ↦ 2*centeredCos s b j t-centeredCos s b (j-1) t) :=
    htwo.sub (hc (j-1))
  rw [intervalIntegral.integral_sub (hleft.intervalIntegrable ..) ((hc (j+1)).intervalIntegrable ..),
    intervalIntegral.integral_sub (htwo.intervalIntegrable ..) ((hc (j-1)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, centered_integral s b j hm, centered_integral s b (j-1) hl,
    centered_integral s b (j+1) hr]
  ring

theorem lc_of_positive_integral (s : Finset ℤ) (coeff : ℤ → ℝ) (j : ℤ) (r : ℝ)
    (hr : 0 < r) (hl : j-1 ∈ s) (hm : j ∈ s) (hu : j+1 ∈ s)
    (hl0 : 0 ≤ coeff (j-1)) (hu0 : 0 ≤ coeff (j+1))
    (hi : 0 < ∫ t in 0..π, 2*(1-cos t)*centeredCos s (fun k ↦ coeff k*r^k) j t) :
    coeff (j-1)*coeff (j+1) < coeff j^2 := by
  rw [second_difference_integral s _ j hl hm hu] at hi
  have hg := (mul_pos_iff_of_pos_left Real.pi_pos).mp hi
  let l := coeff (j-1)*r^(j-1)
  let m := coeff j*r^j
  let u := coeff (j+1)*r^(j+1)
  have hmean : l+u < 2*m := by dsimp [l,u,m]; linarith
  have hls : 0 ≤ l := mul_nonneg hl0 (zpow_pos hr _).le
  have hus : 0 ≤ u := mul_nonneg hu0 (zpow_pos hr _).le
  have hsq : (l+u)^2 < (2*m)^2 := by
    exact sq_lt_sq' (by linarith) hmean
  have hprod : l*u < m^2 := by nlinarith [sq_nonneg (l-u)]
  have he : r^(j-1)*r^(j+1) = (r^j)^2 := by
    rw [← zpow_add₀ hr.ne', sq, ← zpow_add₀ hr.ne']
    congr 1; omega
  have htilt : (coeff (j-1)*coeff (j+1))*(r^j)^2 < (coeff j)^2*(r^j)^2 := by
    calc
      _ = l*u := by dsimp [l,u]; rw [← he]; ring
      _ < m^2 := hprod
      _ = _ := by dsimp [m]; ring
  exact (mul_lt_mul_iff_left₀ (sq_pos_of_pos (zpow_pos hr j))).mp htilt

/-- Closing the sign argument from the four normalized integral estimates.
The estimates are explicit hypotheses, discharged in the written proof. -/
theorem positive_of_four_bands (f : ℝ → ℝ) (hf : Continuous f) (a b c v : ℝ)
    (h0 : 1/4 < v*(∫ t in 0..a, f t))
    (h1 : |v*(∫ t in a..b, f t)| < 1/5)
    (h2 : |v*(∫ t in b..c, f t)| < 1/64)
    (h3 : |v*(∫ t in c..π, f t)| < 1/64) :
    3/160 < v*(∫ t in 0..π, f t) := by
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable a b)
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 b) (hf.intervalIntegrable b c)
  have s3 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 c) (hf.intervalIntegrable c π)
  rw [← s3, ← s2, ← s1]
  have h1' := (abs_lt.mp h1).1
  have h2' := (abs_lt.mp h2).1
  have h3' := (abs_lt.mp h3).1
  linarith

#print axioms second_difference_integral
#print axioms lc_of_positive_integral
#print axioms positive_of_four_bands

end SubsumFourier
