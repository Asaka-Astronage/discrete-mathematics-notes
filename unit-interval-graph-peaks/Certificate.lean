import Mathlib

/-! The two-wall recurrence for both boundary conventions, and algebraic
    certificates used in the analytic proof. All heights and lengths in the
    reflection theorem are universally quantified. -/

namespace HeightLC

/-- Free three-step evolution started at all multiples of the period. -/
def cyclic (p : ℤ) : ℕ → ℤ → ℤ
  | 0, x => if p ∣ x then 1 else 0
  | n+1, x => cyclic p n (x-1) + cyclic p n x + cyclic p n (x+1)

theorem cyclic_period (p : ℤ) (n : ℕ) (x : ℤ) :
    cyclic p n (x+p) = cyclic p n x := by
  induction n generalizing x with
  | zero => simp [cyclic]
  | succ n ih =>
    simp only [cyclic]
    rw [show x+p-1 = (x-1)+p by ring, show x+p+1 = (x+1)+p by ring,
        ih, ih, ih]

theorem cyclic_even (p : ℤ) (n : ℕ) (x : ℤ) :
    cyclic p n (-x) = cyclic p n x := by
  induction n generalizing x with
  | zero => simp [cyclic]
  | succ n ih =>
    simp only [cyclic]
    rw [show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring, ih, ih, ih]
    ring

def image (h s : ℤ) (n : ℕ) (x : ℤ) : ℤ :=
  cyclic (2*h+2+s) n x - cyclic (2*h+2+s) n (x+s)

theorem image_step (h s : ℤ) (n : ℕ) (x : ℤ) :
    image h s (n+1) x = image h s n (x-1) + image h s n x + image h s n (x+1) := by
  simp only [image, cyclic]
  rw [show x+s-1 = x-1+s by ring, show x+s+1 = x+1+s by ring]
  ring

theorem image_ceiling (h s : ℤ) (n : ℕ) : image h s n (h+1) = 0 := by
  unfold image
  rw [show h+1+s = -(h+1)+(2*h+2+s) by ring, cyclic_period, cyclic_even]
  ring

theorem image_floor_M (h : ℤ) (n : ℕ) : image h 2 n (-1) = 0 := by
  unfold image
  rw [cyclic_even]
  norm_num

theorem image_floor_R (h : ℤ) (n : ℕ) : image h 1 n (-1) = -image h 1 n 0 := by
  unfold image
  rw [cyclic_even]
  norm_num

/-- Strip-walk transfer rule, with s=1 for Riordan and s=2 for Motzkin.
    The recursion only calls valid positions when started inside [0,h]. -/
def strip (h s : ℤ) : ℕ → ℤ → ℤ
  | 0, x => if x=0 then 1 else 0
  | n+1, x =>
      (if x=0 then 0 else strip h s n (x-1)) +
      (if x=0 ∧ s=1 then 0 else strip h s n x) +
      (if x=h then 0 else strip h s n (x+1))

theorem image_eq_strip (h s : ℤ) (hs : s=1 ∨ s=2) (n : ℕ)
    (x : ℤ) (hx : 0 ≤ x) (hxh : x ≤ h) :
    image h s n x = strip h s n x := by
  induction n generalizing x with
  | zero =>
    have h1 : (2*h+2+s ∣ x) ↔ x=0 := by
      constructor
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hx (by omega)
      · rintro rfl
        exact dvd_zero _
    have h2 : ¬(2*h+2+s ∣ x+s) := by
      intro hh
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ x+s)
        (by omega : x+s < 2*h+2+s) hh
      omega
    simp [image, cyclic, strip, h1, h2]
  | succ n ih =>
    rw [image_step, strip]
    have right : image h s n (x+1) = (if x=h then 0 else strip h s n (x+1)) := by
      split
      · rename_i heq
        rw [heq, image_ceiling]
      · exact ih _ (by omega) (by omega)
    rw [right]
    by_cases atZero : x=0
    · subst x
      rcases hs with hs | hs <;> subst s
      · simp [image_floor_R]
      · simp [image_floor_M, ih 0 (by omega) hxh]
    · simp [atZero, ih x hx hxh, ih (x-1) (by omega) (by omega)]

/-- Integer displacement kernel without either wall. -/
def free : ℕ → ℤ → ℤ
  | 0, x => if x=0 then 1 else 0
  | n+1, x => free n (x-1) + free n x + free n (x+1)

theorem cyclic_as_sum (p : ℤ) (hp : 0 < p) (kmax : ℤ) (n : ℕ) (x : ℤ)
    (hl : -kmax*p+n ≤ x) (hr : x+n ≤ kmax*p) :
    cyclic p n x = ∑ k ∈ Finset.Icc (-kmax) kmax, free n (x+k*p) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hl hr
    by_cases divides : p ∣ x
    · obtain ⟨q, rfl⟩ := divides
      have low : -kmax ≤ q := by
        apply (mul_le_mul_iff_left₀ hp).mp
        linarith only [hl]
      have high : q ≤ kmax := by
        apply (mul_le_mul_iff_left₀ hp).mp
        linarith only [hr]
      have key (k : ℤ) : p*q+k*p=0 ↔ k = -q := by
        constructor
        · intro eq
          have h : (k+q)*p=0 := by linarith
          have := (mul_eq_zero.mp h).resolve_right (ne_of_gt hp)
          omega
        · rintro rfl
          ring
      have mem : -q ∈ Finset.Icc (-kmax) kmax := by
        simp only [Finset.mem_Icc]
        omega
      simp [cyclic, free, key, mem]
    · have key (k : ℤ) : x+k*p ≠ 0 := by
        intro zero
        apply divides
        exact ⟨-k, by linarith⟩
      simp [cyclic, free, divides, key]
  | succ n ih =>
    rw [cyclic, ih (x-1) (by omega) (by omega), ih x (by omega) (by omega),
      ih (x+1) (by omega) (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [free, show x+k*p-1 = x-1+k*p by ring, show x+k*p+1 = x+1+k*p by ring]

/-- Exact two-wall image formula, also for the loop-free lower boundary. -/
theorem reflected_return (h s : ℤ) (hh : 0 ≤ h) (hs : s=1 ∨ s=2) (n : ℕ)
    (kmax : ℤ) (hk : s+n ≤ kmax*(2*h+2+s)) :
    strip h s n 0 = ∑ k ∈ Finset.Icc (-kmax) kmax,
      (free n (k*(2*h+2+s)) - free n (k*(2*h+2+s)+s)) := by
  have hp : 0 < 2*h+2+s := by omega
  rw [← image_eq_strip h s hs n 0 (by omega) hh, image,
      cyclic_as_sum _ hp kmax n 0 (by rw [neg_mul]; omega) (by omega),
      cyclic_as_sum _ hp kmax n (0+s) (by rw [neg_mul]; omega) (by omega),
      ← Finset.sum_sub_distrib]
  simp [add_comm s]

/-- The order-two Cauchy–Binet inequality used for convolution of two
    log-concave rows. The four functions can be rows/columns of Toeplitz matrices. -/
theorem minor_of_product {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (a b c d : ι → ℝ)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → a j*b i ≤ a i*b j)
    (hcd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → c j*d i ≤ c i*d j) :
    (∑ i ∈ s, a i*d i) * (∑ i ∈ s, b i*c i) ≤
    (∑ i ∈ s, a i*c i) * (∑ i ∈ s, b i*d i) := by
  have pair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (a i*d i)*(b j*c j) + (b i*c i)*(a j*d j) ≤
      (a i*c i)*(b j*d j) + (b i*d i)*(a j*c j) := by
    rcases le_total i j with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hab i hi j hj h))
                            (sub_nonneg.mpr (hcd i hi j hj h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hab j hj i hi h))
                            (sub_nonneg.mpr (hcd j hj i hi h))]
  have h := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (pair i hi)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

open MeasureTheory

/-- Integrating the cross inequality on two independent unit intervals. -/
theorem unit_integrals_lc (a b c : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 1)
    (hb : IntervalIntegrable b volume 0 1)
    (hc : IntervalIntegrable c volume 0 1)
    (hcross : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      a x*c y ≤ b x*b y) :
    (∫ x in (0:ℝ)..1, a x) * (∫ y in (0:ℝ)..1, c y) ≤
    (∫ x in (0:ℝ)..1, b x)^2 := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :=
    intervalIntegral.integral_mono_on zero_le_one (hc.const_mul (a x))
      (hb.const_mul (b x)) (hcross x hx)
  simp only [intervalIntegral.integral_const_mul] at h
  have H := intervalIntegral.integral_mono_on zero_le_one
    (ha.mul_const (∫ y in (0:ℝ)..1, c y)) (hb.mul_const (∫ y in (0:ℝ)..1, b y)) h
  simpa only [intervalIntegral.integral_mul_const, pow_two] using H

/-- Consecutive unit masses of a positive profile have the desired inequality
    when its unit-shift ratio is decreasing (only the local interval is used). -/
theorem successive_integrals_lc (g : ℝ → ℝ) (r : ℝ) (cont : Continuous g)
    (pos : ∀ t ∈ Set.Icc (r-2) r, 0 < g t)
    (ratio : AntitoneOn (fun t => g (t+1)/g t) (Set.Icc (r-2) r)) :
    (∫ x in (0:ℝ)..1, g (r-2+x)) * (∫ x in (0:ℝ)..1, g (r+x)) ≤
    (∫ x in (0:ℝ)..1, g (r-1+x))^2 := by
  apply unit_integrals_lc
  · exact (cont.comp (continuous_const.add continuous_id)).intervalIntegrable ..
  · exact (cont.comp (continuous_const.add continuous_id)).intervalIntegrable ..
  · exact (cont.comp (continuous_const.add continuous_id)).intervalIntegrable ..
  intro x hx y hy
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  have X : r-2+x ∈ Set.Icc (r-2) r := ⟨by linarith, by linarith⟩
  have Y : r-1+y ∈ Set.Icc (r-2) r := ⟨by linarith, by linarith⟩
  have H := (div_le_div_iff₀ (pos _ Y) (pos _ X)).mp (ratio X Y (by linarith))
  rw [show r-1+y+1 = r+y by ring, show r-2+x+1 = r-1+x by ring] at H
  linarith

/-- Algebraic core of the Euler-derivative curvature test. -/
theorem curvature_identity (a b c : ℝ) :
    (b-a)^2 - a*(c-3*b+2*a) = b^2+a*b-a^2-a*c := by ring

theorem principal_margin (u v w z : ℝ) (hz : 25 ≤ z)
    (hu : 2*z-3 ≤ u) (hv : 4*z ≤ v) (hvw : v+w ≤ 45*z) :
    4*z*u^2 < (u^2-v)^2 + u*(u^2-v) - u^2 - u*(u^3-3*u*v+w) := by
  have hu0 : 0 < u := by linarith
  have hratio : v+w ≤ 24*u := by linarith
  have hpos : 0 < v+u-1-4*z-24 := by linarith
  nlinarith [mul_pos (sq_pos_of_pos hu0) hpos,
             mul_nonneg hu0.le (sub_nonneg.mpr hratio), sq_nonneg v]

/-- The exponential tilting step: it suffices to majorize an arithmetic mean
    since the two reciprocal tilt factors cancel in the product. -/
theorem tilt_implies_lc (left mid right scale : ℝ) (hs : 0 < scale)
    (hl : 0 ≤ left) (hr : 0 ≤ right)
    (gap : left / scale + scale * right < 2 * mid) :
    left * right < mid^2 := by
  have A : 0 ≤ left / scale := div_nonneg hl hs.le
  have B : 0 ≤ scale * right := mul_nonneg hs.le hr
  have prod : left / scale * (scale * right) = left * right := by
    field_simp
  have sq : (left / scale + scale * right)^2 < (2 * mid)^2 := by
    nlinarith [mul_pos (sub_pos.mpr gap)
      (by linarith : 0 < 2 * mid + (left / scale + scale * right))]
  nlinarith [sq_nonneg (left / scale - scale * right)]

end HeightLC
