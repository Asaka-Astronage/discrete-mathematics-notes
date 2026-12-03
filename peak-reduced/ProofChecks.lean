import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
Formal sublemmas for the proof of Conjecture 6.8.  None of these theorems
assumes that a Motzkin or Riordan height row is log-concave.
-/

open Set MeasureTheory
open scoped Interval

namespace PeakHeight

/-- Walk counts indexed by the endpoint, extended by zero outside the strip. -/
def strip (groundFree : Bool) (cap : ℕ) : ℕ → ℤ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | n+1, i =>
    if 0 ≤ i ∧ i ≤ (cap : ℤ) then
      strip groundFree cap n (i-1) +
        (if groundFree = true ∨ i ≠ 0 then strip groundFree cap n i else 0) +
          strip groundFree cap n (i+1)
    else 0

private theorem strip_outside (g : Bool) (b n : ℕ) (i : ℤ)
    (hout : i < 0 ∨ (b : ℤ) < i) : strip g b n i = 0 := by
  cases n with
  | zero => simp [strip, show i ≠ 0 by omega]
  | succ n => simp [strip, show ¬ (0 ≤ i ∧ i ≤ (b : ℤ)) by omega]

/-- The period of the two-wall image sum forces the upper wall to vanish.
    Antisymmetry gives the two different lower boundary conditions. -/
theorem image_walls (b : ℕ) (d : ℤ) (f : ℤ → ℤ)
    (periodic : ∀ i, f (i+(2*(b : ℤ)+2+d)) = f i)
    (antisymmetric : ∀ i, f (-d-i) = -(f i)) :
    f ((b : ℤ)+1) = 0 ∧ (d=2 → f (-1) = 0) ∧ (d=1 → f (-1) = -f 0) := by
  constructor
  · have h := periodic (-d-((b : ℤ)+1))
    rw [show -d-((b : ℤ)+1)+(2*(b : ℤ)+2+d) = (b : ℤ)+1 by ring,
      antisymmetric] at h
    omega
  constructor
  · rintro rfl
    have h := antisymmetric (-1)
    norm_num at h
    omega
  · rintro rfl
    simpa using antisymmetric 0

/-- Identification of an image sum with the confined walk, from its two walls.
    A ground loop corresponds to an absorbing ghost at -1. Without that loop,
    the ghost is the negative of the ground value. -/
theorem identify_strip (g : Bool) (b : ℕ) (u : ℕ → ℤ → ℤ)
    (start : ∀ i : ℤ, 0 ≤ i → i ≤ (b : ℤ) → u 0 i = if i = 0 then 1 else 0)
    (step : ∀ n i, u (n+1) i = u n (i-1) + u n i + u n (i+1))
    (top : ∀ n, u n ((b : ℤ)+1) = 0)
    (bottom : ∀ n, u n (-1) = if g = true then 0 else -u n 0) :
    ∀ n i, 0 ≤ i → i ≤ (b : ℤ) → u n i = strip g b n i := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    intro i hi hb
    have right : u n (i+1) = strip g b n (i+1) := by
      by_cases ht : i = (b : ℤ)
      · subst i
        rw [top, strip_outside g b n _ (Or.inr (by omega))]
      · exact ih _ (by omega) (by omega)
    rw [step, strip, ite_eq_left ⟨hi, hb⟩, right]
    by_cases hz : i = 0
    · subst i
      simp only [zero_sub]
      rw [bottom, strip_outside g b n (-1) (Or.inl (by decide))]
      have hg := ih 0 (by omega) hb
      cases g <;> simp_all
    · rw [ih (i-1) (by omega) (by omega), ih i hi hb, ite_eq_left (Or.inr hz)]

/-- Passing a decreasing one-step ratio through three consecutive unit integrals. -/
theorem integral_logconcavity (f : ℝ → ℝ) (x : ℝ) (hf : ContinuousOn f (Icc (x-2) (x+1)))
    (pos : ∀ t ∈ Icc (x-2) (x+1), 0 < f t)
    (ratio : AntitoneOn (fun t => f (t + 1) / f t) (Icc (x - 2) x)) :
    (∫ t in (x-2)..(x-1), f t) * (∫ t in x..(x+1), f t) ≤
      (∫ t in (x-1)..x, f t) ^ 2 := by
  let r := f x / f (x - 1)
  have intervals (a b : ℝ) (hab : a ≤ b) (hlo : x-2 ≤ a) (hhi : b ≤ x) :
      IntervalIntegrable (fun t => r * f t) volume a b ∧
      IntervalIntegrable (fun t => f (t+1)) volume a b := by
    constructor
    · apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact continuousOn_const.mul (hf.mono (fun t ht => ⟨hlo.trans ht.1, by linarith [ht.2]⟩))
    · apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact hf.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have left : r * (∫ t in (x-2)..(x-1), f t) ≤ ∫ t in (x-1)..x, f t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := x-2) (b := x-1)
      (f := fun t => r * f t) (g := fun t => f (t+1)) (by linarith)
      (intervals _ _ (by linarith) (by linarith) (by linarith)).1
      (intervals _ _ (by linarith) (by linarith) (by linarith)).2 (by
        intro t ht
        have h := ratio (a := t) (b := x-1) ⟨ht.1, by linarith [ht.2]⟩
          ⟨by linarith, by linarith⟩ ht.2
        dsimp only at h
        rw [show x - 1 + 1 = x by ring] at h
        exact (le_div_iff₀ (pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mp h)
    simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
      show x - 2 + 1 = x - 1 by ring, show x - 1 + 1 = x by ring] using h
  have right : (∫ t in x..(x+1), f t) ≤ r * ∫ t in (x-1)..x, f t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := x-1) (b := x)
      (f := fun t => f (t+1)) (g := fun t => r * f t) (by linarith)
      (intervals _ _ (by linarith) (by linarith) (by linarith)).2
      (intervals _ _ (by linarith) (by linarith) (by linarith)).1 (by
        intro t ht
        have h := ratio (a := x-1) (b := t) ⟨by linarith, by linarith⟩
          ⟨by linarith [ht.1], ht.2⟩ ht.1
        dsimp only at h
        rw [show x - 1 + 1 = x by ring] at h
        exact (div_le_iff₀ (pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mp h)
    simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
      show x - 1 + 1 = x by ring] using h
  have hl : 0 ≤ ∫ t in (x-2)..(x-1), f t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => (pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
  have hm : 0 ≤ ∫ t in (x-1)..x, f t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => (pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
  calc
    _ ≤ (∫ t in (x-2)..(x-1), f t) * (r * ∫ t in (x-1)..x, f t) :=
      mul_le_mul_of_nonneg_left right hl
    _ = (r * ∫ t in (x-2)..(x-1), f t) * (∫ t in (x-1)..x, f t) := by ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right left hm

private theorem antitone_interval {a b : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hn : ∀ t ∈ Icc a b, u' t ≤ 0) : AntitoneOn u (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hu t (interior_subset ht)).deriv ▸ hn t (interior_subset ht))

/-- The local curvature test used to pass from B' to neighboring height counts. -/
theorem integral_lc_of_curvature (f fp fpp : ℝ → ℝ) (x : ℝ)
    (hf : ∀ t ∈ Icc (x-2) (x+1), HasDerivAt f (fp t) t)
    (hp : ∀ t ∈ Icc (x-2) (x+1), HasDerivAt fp (fpp t) t)
    (pos : ∀ t ∈ Icc (x-2) (x+1), 0 < f t)
    (hcurv : ∀ t ∈ Icc (x-2) (x+1), fpp t * f t ≤ (fp t)^2) :
    (∫ t in (x-2)..(x-1), f t) * (∫ t in x..(x+1), f t) ≤
      (∫ t in (x-1)..x, f t) ^ 2 := by
  have slopes : AntitoneOn (fun t => fp t / f t) (Icc (x-2) (x+1)) := by
    apply antitone_interval (u' := fun t => (fpp t*f t-fp t*fp t)/(f t)^2)
    · intro t ht
      exact (hp t ht).div (hf t ht) (pos t ht).ne'
    · intro t ht
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by simpa only [pow_two] using hcurv t ht)) (sq_nonneg _)
  apply integral_logconcavity f x (fun t ht => (hf t ht).continuousAt.continuousWithinAt) pos
  have bounds (t : ℝ) (ht : t ∈ Icc (x-2) x) :
      t ∈ Icc (x-2) (x+1) ∧ t+1 ∈ Icc (x-2) (x+1) :=
    ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  apply antitone_interval (u' := fun t => (fp (t+1)*f t-f (t+1)*fp t)/(f t)^2)
  · intro t ht
    obtain ⟨h₀,h₁⟩ := bounds t ht
    have shift : HasDerivAt (fun z : ℝ => z+1) 1 t := (hasDerivAt_id t).add_const 1
    have shifted : HasDerivAt (fun z => f (z+1)) (fp (t+1)) t := by
      simpa only [mul_one, Function.comp_def] using (hf (t+1) h₁).comp t shift
    exact shifted.div (hf t h₀) (pos t h₀).ne'
  · intro t ht
    obtain ⟨h₀,h₁⟩ := bounds t ht
    have h := (div_le_div_iff₀ (pos (t+1) h₁) (pos t h₀)).mp
      (slopes h₀ h₁ (show t ≤ t+1 by linarith))
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [sub_nonpos]
    simpa only [mul_comm] using h

/-- The two-row Cauchy--Binet inequality used in the high-degree convolution argument. -/
theorem two_row_product {ι : Type*} [LinearOrder ι] (S : Finset ι) (a b c d : ι → ℝ)
    (hA : ∀ i ∈ S, ∀ j ∈ S, i < j → 0 ≤ a i*b j-a j*b i)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i < j → 0 ≤ c i*d j-c j*d i) :
    0 ≤ (∑ i ∈ S, a i*c i)*(∑ j ∈ S, b j*d j) -
        (∑ i ∈ S, a i*d i)*(∑ j ∈ S, b j*c j) := by
  have hn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i*b j-a j*b i)*(c i*d j-c j*d i) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    rcases lt_trichotomy i j with hij|hij|hij
    · exact mul_nonneg (hA i hi j hj hij) (hB i hi j hj hij)
    · simp [hij]
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hA j hj i hi hij])
        (by linarith [hB j hj i hi hij])
  have expand : (∑ i ∈ S, ∑ j ∈ S, (a i*b j-a j*b i)*(c i*d j-c j*d i)) =
      ∑ i ∈ S, ∑ j ∈ S, ((a i*c i)*(b j*d j) - (a i*d i)*(b j*c j) -
                           (b i*c i)*(a j*d j) + (b i*d i)*(a j*c j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [expand] at hn
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hn
  linarith only [hn]

/-- The same log-concavity inequality on every other term of a positive run. -/
theorem stride_two (a b c d e : ℝ) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hl : a*c ≤ b^2) (hm : b*d ≤ c^2) (hr : c*e ≤ d^2) : a*e ≤ c^2 := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hc)).mp
  calc
    (a*e)*c^2 = (a*c)*(c*e) := by ring
    _ ≤ b^2*d^2 := mul_le_mul hl hr (mul_nonneg hc.le he) (sq_nonneg _)
    _ = (b*d)*(b*d) := by ring
    _ ≤ c^2*c^2 := mul_le_mul hm hm (mul_nonneg hb hd) (sq_nonneg _)

/-- Euler derivatives translated into the ordinary curvature determinant. -/
theorem euler_curvature (g₁ g₂ g₃ : ℝ) :
    (g₂-g₁)^2 - g₁*(g₃-3*g₂+2*g₁) = g₂^2+g₁*g₂-g₁^2-g₁*g₃ := by ring

/-- Two independent shifts of a geometric factor preserve the LC comparison. -/
theorem geometric_lc (a b c K r : ℝ) (hK : 0 < K) (hr : 0 < r)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 2*b > a+c) :
    (K/r*a)*(K*r*c) < (K*b)^2 := by
  have hb : 0 < b := by linarith
  have hp := mul_pos (show 0 < 2*b-(a+c) by linarith)
    (show 0 < 2*b+(a+c) by linarith)
  have hbc : a*c < b^2 := by nlinarith [sq_nonneg (a-c)]
  calc
    _ = K^2*(a*c) := by field_simp
    _ < K^2*b^2 := mul_lt_mul_of_pos_left hbc (sq_pos_of_pos hK)
    _ = _ := by ring

theorem tilt_bound (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    3*r*(1+r)^2 ≤ 2*(1+4*r+r^2) := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
    (show 0 ≤ 3*r^2+7*r+2 by positivity)
  nlinarith

theorem variance_upper (r : ℝ) (hr : 0 ≤ r) :
    3*(r+4*r^2+r^3) ≤ 2*(1+r+r^2)^2 := by
  have hh := mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ 2+5*r+2*r^2 by positivity)
  nlinarith

theorem largeK_curvature (K A B C : ℝ) (hk : 100 ≤ K)
    (ha : 0.6*K-4 ≤ A) (hb : B ≤ -1.2*K+6) (hb' : -(2*K+6) ≤ B)
    (hc : C ≤ 5*K+21) :
    B-A+(C-B)/A-(B/A)^2+1 < 0 := by
  have hA : 0 < A := by linarith
  have hh : (C-B)/A < 14 := (div_lt_iff₀ hA).mpr (by linarith)
  nlinarith [sq_nonneg (B/A)]

def moment : ℕ → ℚ
  | 0 => 1
  | 1 => 4/5
  | n+2 => (n+1 : ℕ) * moment n

def inflated (n : ℕ) : ℚ := moment n * (51/50 : ℚ)^(n+1)

def bound (p b : ℕ) (u : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (b+1), (b.choose i : ℚ) * (13/50 : ℚ)^i * u (p+i)

/-- All four Gaussian error bounds from the integral proof, in exact rationals. -/
theorem gaussian_budget :
    bound 4 3 inflated / (3*70^2) < 1/1000 ∧
    2*bound 5 3 inflated/(3*140) + bound 6 3 inflated/(8*20000) < 154/1000 ∧
    3*(13/50)*bound 4 2 moment / 70 < 83/1000 ∧
    (bound 0 3 inflated + bound 2 3 inflated)/1000 < 6/1000 := by
  norm_num [bound, inflated, moment, Finset.sum_range_succ, Nat.choose]

theorem final_slack :
    (0 : ℚ) < 1-9*(13/50)^2-1/1000-154/1000-83/1000-6/1000-1/1000 := by norm_num

/-- Confined Motzkin walks, with the optional removal of the ground loop. -/
private def confined (riordan : Bool) (length cap : Nat) : Nat := Id.run do
  let mut row := (Array.replicate (cap+2) (0 : Nat)).set! 0 1
  for _ in List.range length do
    let mut next : Array Nat := #[]
    for i in List.range (cap+1) do
      let down := if i == 0 then 0 else row[i-1]!
      let level := if riordan && i == 0 then 0 else row[i]!
      next := next.push (down+level+row[i+1]!)
    row := next.push 0
  return row[0]!

/-- Direct binomial normalization, independently of the cleared factor j(D-j). -/
private def earlyULC (riordan : Bool) (n j : Nat) : Bool := Id.run do
  let L := n-1
  let d := L/2+1
  let one := confined riordan L (j-3)
  let two := confined riordan L (j-2)
  let three := confined riordan L (j-1)
  let four := confined riordan L j
  let a := two-one
  let b := three-two
  let c := four-three
  return decide (a*c < b^2 ∧ b^2 * d.choose (j-1) * d.choose (j+1) < a*c*(d.choose j)^2)

#guard earlyULC false 80 13
#guard earlyULC true 86 14

end PeakHeight
