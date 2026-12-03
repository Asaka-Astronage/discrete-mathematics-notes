import Mathlib.Tactic

/- Finite averaging and arithmetic from PARTIAL_PROOF.md, Section 3.
   This file does not assume or assert Conjecture 9.3. -/
namespace PeakBounds

theorem tangent_bound {H θ : ℝ} (hH : 1 ≤ H) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (bound : H ≤ 1 + 3 * (1 - θ)) : (H + θ)^2 ≤ 4 * H := by
  let d := 1 - θ
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 1 := by dsimp [d]; linarith
  have hle : H - 1 ≤ 3*d := by dsimp [d]; linarith
  have h0 : 0 ≤ H - 1 := by linarith
  have h1 : (H-1) * (3*d-(H-1)) ≥ 0 := mul_nonneg h0 (by linarith)
  have h2 : d * (3*d-(H-1)) ≥ 0 := mul_nonneg hd (by linarith)
  have h3 : d * (1-d) ≥ 0 := mul_nonneg hd (by linarith)
  change 0 ≤ 1 - θ at hd
  dsimp [d] at h1 h2 h3
  nlinarith

theorem three_factor_interior (k U : ℝ) (hk : 1 ≤ k) (hU : 3 ≤ U) :
    ((U+1)*k*(k+5))/((U-1)*(k+1)*(k+2)) ≤
      1 + 3*(1 - k*U/((k+1)*(U+2))) := by
  have h1 : 0 < U-1 := by linarith
  have h2 : 0 < k+1 := by linarith
  have h3 : 0 < k+2 := by linarith
  have h4 : 0 < U+2 := by linarith
  have eqn :
      (U-1)*(k+2)*((k+1)*(U+2)+3*(2*k+U+2)) -
        (U+1)*k*(k+5)*(U+2) =
      (k+8)*(U-3)^2+(4*k^2+9*k+56)*(U-3)+2*(k-4)^2+48 := by ring
  have p : 0 ≤ (k+8)*(U-3)^2+(4*k^2+9*k+56)*(U-3)+2*(k-4)^2+48 := by
    have : 0 ≤ U-3 := by linarith
    positivity
  have rhs :
      1 + 3 * (1 - k*U/((k+1)*(U+2))) =
      ((k+1)*(U+2)+3*(2*k+U+2))/((k+1)*(U+2)) := by
    field_simp
    ring
  rw [rhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : 0 ≤ (U-1)*(k+2)*((k+1)*(U+2)+3*(2*k+U+2)) -
      (U+1)*k*(k+5)*(U+2) := eqn.symm ▸ p
  nlinarith [mul_nonneg (le_of_lt h2) hn]

theorem upper_boundary_slack (k : ℝ) :
    k*(k+5) < (k+1)*(k+4) := by nlinarith

/-- The finite averaging step in Section 3 of PARTIAL_PROOF.md. -/
theorem finite_mixture {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (A B θ : ℝ) (hA : 0 < A) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxA : ∀ i, x i ≤ A) (hyB : ∀ i, y i ≤ B)
    (hcurve : ∀ i, x i * y i ≤ θ)
    (hdisc : (A*B+θ)^2 ≤ 4*(A*B)) :
    (∑ i, w i * x i) * (∑ i, w i * y i) ≤ 1 := by
  let X := ∑ i, w i * x i
  let Y := ∑ i, w i * y i
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)
  have point (i : ι) : B*x i + A*y i ≤ A*B+θ := by
    have box := mul_nonneg (sub_nonneg.mpr (hxA i)) (sub_nonneg.mpr (hyB i))
    nlinarith [hcurve i]
  have hsum : B*X+A*Y ≤ A*B+θ := calc
    B*X+A*Y = ∑ i, w i*(B*x i+A*y i) := by
      dsimp [X,Y]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    _ ≤ ∑ i, w i*(A*B+θ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (point i) (hw i)
    _ = (∑ i, w i)*(A*B+θ) := by rw [Finset.sum_mul]
    _ = A*B+θ := by rw [hw1, one_mul]
  have positiveSum : 0 ≤ (A*B+θ)+(B*X+A*Y) := by positivity
  have squares := mul_nonneg (sub_nonneg.mpr hsum) positiveSum
  change X*Y ≤ 1
  by_contra! hxy
  have opp := mul_pos (mul_pos hA hB) (sub_pos.mpr hxy)
  nlinarith [sq_nonneg (B*X-A*Y)]

end PeakBounds
