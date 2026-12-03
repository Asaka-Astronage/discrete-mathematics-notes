import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Single-factor and product error estimates used in the Fourier proof. -/

open Finset MeasureTheory intervalIntegral
open scoped BigOperators

namespace SubsumCharacteristic

noncomputable def phase (w : ℝ) : ℂ := Complex.exp ((w:ℂ)*Complex.I)
noncomputable def quad (w : ℝ) : ℂ :=
  1 + (w:ℂ)*Complex.I + ((w:ℂ)*Complex.I)^2/2

private theorem integral_shift_square :
    (∫ t in (0:ℝ)..1, (1-t)^2) = 1/3 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -(1-t)^3/3) ((1-x)^2) x := by
    convert! ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow 3).neg.div_const 3) using 1
    simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ ↦ hd x) (by apply Continuous.intervalIntegrable; fun_prop)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 400000 in
/-- Uniform even for weights whose phase is outside the central arc. -/
theorem phase_taylor_two (w : ℝ) : ‖phase w - quad w‖ ≤ |w|^3/6 := by
  let z : ℂ := (w:ℂ)*Complex.I
  let F : ℂ → ℂ := fun t ↦ Complex.exp (t*z) * (1+(1-t)*z+((1-t)*z)^2/2)
  let dF : ℂ → ℂ := fun t ↦ Complex.exp (t*z)*z^3*(1-t)^2/2
  have hd (x : ℂ) : HasDerivAt F (dF x) x := by
    have he := ((hasDerivAt_id x).mul_const z).cexp
    have ht := ((hasDerivAt_const x (1:ℂ)).sub (hasDerivAt_id x)).mul_const z
    convert! he.mul (((hasDerivAt_const x (1:ℂ)).add ht).add ((ht.pow 2).div_const 2)) using 1
    simp [dF]; ring
  have hdc : Continuous dF := (((Complex.continuous_exp.comp (continuous_id.mul_const z)).mul_const
    (z^3)).mul ((continuous_const.sub continuous_id).pow 2)).div_const 2
  have hc : Continuous (fun t : ℝ ↦ dF (t:ℂ)) := hdc.comp Complex.continuous_ofReal
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ ↦ F (t:ℂ)) (f' := fun t : ℝ ↦ dF (t:ℂ))
    (fun x _ ↦ (hd (x:ℂ)).comp_ofReal) (hc.intervalIntegrable ..)
  have hnorm (t : ℝ) : ‖dF (t:ℂ)‖ = |w|^3/2*(1-t)^2 := by
    have hphase : ‖Complex.exp ((t:ℂ)*z)‖ = 1 := by
      rw [show (t:ℂ)*z = ((t*w:ℝ):ℂ)*Complex.I by dsimp [z]; push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hdif : (1:ℂ)-(t:ℂ) = ((1-t:ℝ):ℂ) := by push_cast; rfl
    have hnz : ‖z‖ = |w| := by simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    have hnd : ‖(1:ℂ)-(t:ℂ)‖ = |1-t| := by rw [hdif,Complex.norm_real,Real.norm_eq_abs]
    unfold dF
    rw [norm_div, norm_mul, norm_mul, hphase, one_mul, norm_pow, norm_pow, hnz, hnd, sq_abs]
    norm_num
    ring
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun t : ℝ ↦ dF (t:ℂ))
    (by norm_num : (0:ℝ) ≤ 1)
  rw [hFTC] at h
  simp_rw [hnorm] at h
  rw [intervalIntegral.integral_const_mul, integral_shift_square] at h
  simpa [F, phase, quad, z] using h.trans_eq (show |w|^3/2*(1/3) = |w|^3/6 by ring)

noncomputable def centered (q w : ℝ) : ℂ :=
  ((1-q:ℝ):ℂ)*phase (-q*w) + (q:ℂ)*phase ((1-q)*w)

theorem bernoulli_taylor (q w : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ‖centered q w - (1-((q*(1-q)*w^2/2:ℝ):ℂ))‖ ≤ q*(1-q)*|w|^3/6 := by
  let a := -q*w
  let b := (1-q)*w
  have quad_mix : ((1-q:ℝ):ℂ)*quad a + (q:ℂ)*quad b = 1-((q*(1-q)*w^2/2:ℝ):ℂ) := by
    dsimp [quad,a,b]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hv : 0 ≤ 1-q := by linarith
  have hw : 0 ≤ |w|^3 := by positivity
  have hmoment : (1-q)*q^3 + q*(1-q)^3 ≤ q*(1-q) := by
    nlinarith [sq_nonneg (q*(1-q))]
  calc
    _ = ‖((1-q:ℝ):ℂ)*(phase a-quad a)+(q:ℂ)*(phase b-quad b)‖ := by
      rw [← quad_mix]; congr 1; dsimp [centered,a,b]; ring
    _ ≤ ‖((1-q:ℝ):ℂ)*(phase a-quad a)‖ + ‖(q:ℂ)*(phase b-quad b)‖ := norm_add_le _ _
    _ = (1-q)*‖phase a-quad a‖ + q*‖phase b-quad b‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv, abs_of_nonneg hq]
    _ ≤ (1-q)*(|a|^3/6) + q*(|b|^3/6) := add_le_add
      (mul_le_mul_of_nonneg_left (phase_taylor_two _) hv)
      (mul_le_mul_of_nonneg_left (phase_taylor_two _) hq)
    _ ≤ _ := by
      simp only [a,b,abs_mul,abs_neg,abs_of_nonneg hq,abs_of_nonneg hv]
      nlinarith [mul_le_mul_of_nonneg_right hmoment hw]

private theorem nonneg_of_derivatives (f d : ℝ → ℝ) (h : ∀ x, HasDerivAt f (d x) x)
    (h0 : 0 ≤ f 0) (hd : ∀ x, 0 ≤ x → 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun y _ ↦ (h y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (h y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(h y).deriv]; exact hd y (interior_subset hy))
  exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx)

theorem exp_neg_error (y : ℝ) (hy : 0 ≤ y) :
    |Real.exp (-y)-(1-y)| ≤ y^2/2 := by
  have hl (x : ℝ) : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1-t+t^2/2-Real.exp (-t))
      (-1+x+Real.exp (-x)) x := by
    convert! (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (hasDerivAt_id x).neg.exp using 1
    simp
  have hh := nonneg_of_derivatives _ _ hd (by norm_num) (fun x _ ↦ by linarith [hl x]) hy
  rw [abs_of_nonneg (sub_nonneg.mpr (hl y))]
  linarith

theorem cosine_bounds (x : ℝ) (hx : 0 ≤ x) :
    x^2/2-x^4/24 ≤ 1-Real.cos x ∧ 1-Real.cos x ≤ x^2/2 := by
  have lower (y : ℝ) : 1-Real.cos y ≤ y^2/2 := by
    have h := Real.cos_two_mul (y/2)
    rw [show 2*(y/2)=y by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (y/2),Real.sin_sq_le_sq (x := y/2)]
  have ds (y : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sin t-t+t^3/6) (Real.cos y-1+y^2/2) y := by
    convert! ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add (((hasDerivAt_id y).pow 3).div_const 6) using 1
    simp; ring
  have hs (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Real.sin y-y+y^3/6 :=
    nonneg_of_derivatives _ _ ds (by norm_num) (fun u _ ↦ by linarith [lower u]) hy
  have dc (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 1-t^2/2+t^4/24-Real.cos t)
      (-y+y^3/6+Real.sin y) y := by
    convert! (((hasDerivAt_const y (1:ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    simp; ring
  have hh := nonneg_of_derivatives _ _ dc (by norm_num) (fun u hu ↦ by linarith [hs u hu]) hx
  exact ⟨by linarith, lower x⟩

/-- Exact factor variance and Fourier modulus. -/
theorem bernoulli_norm_sq (q w : ℝ) :
    ‖centered q w‖^2 = 1-2*q*(1-q)*(1-Real.cos w) := by
  have hphase (x y : ℝ) : phase (x+y) = phase x*phase y := by simp [phase,add_mul,Complex.exp_add]
  have hex : centered q w = phase (-q*w)*(((1-q:ℝ):ℂ)+(q:ℂ)*phase w) := by
    unfold centered
    rw [show (1-q)*w = -q*w+w by ring, hphase]; ring
  have hnorm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hex, norm_mul, hnorm, one_mul, Complex.sq_norm, Complex.normSq_apply]
  have htrig := congrArg (fun y : ℝ ↦ q^2*y) (Real.sin_sq_add_cos_sq w)
  simp [phase, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith

theorem bernoulli_envelope (q w : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hw : 0 ≤ w) :
    ‖centered q w‖ ≤ Real.exp (-(q*(1-q))*w^2/2+(q*(1-q))*w^4/24) := by
  let H := q*(1-q)*(1-Real.cos w)
  have hs : ‖centered q w‖^2 ≤ (Real.exp (-H))^2 := by
    rw [bernoulli_norm_sq, sq, ← Real.exp_add]
    have ht := Real.add_one_le_exp (-H + -H)
    dsimp [H] at ht ⊢
    linarith
  have hnorm : ‖centered q w‖ ≤ Real.exp (-H) := by nlinarith [Real.exp_pos (-H)]
  refine hnorm.trans (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (cosine_bounds w hw).1 (mul_nonneg hq (sub_nonneg.mpr hu))
  dsimp [H]; linarith

theorem bernoulli_gaussian_error (q w : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ‖centered q w - (Real.exp (-(q*(1-q)*w^2/2)):ℂ)‖ ≤
      q*(1-q)*|w|^3/6+(q*(1-q))^2*w^4/8 := by
  let y := q*(1-q)*w^2/2
  have hy : 0 ≤ y := by dsimp [y]; positivity [sub_nonneg.mpr hu]
  have hgauss : ‖((1-y:ℝ):ℂ) - (Real.exp (-y):ℂ)‖ ≤ y^2/2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact exp_neg_error y hy
  have h := dist_triangle (centered q w) ((1-y:ℝ):ℂ) ((Real.exp (-y)):ℂ)
  simp only [dist_eq_norm] at h
  have ht := bernoulli_taylor q w hq hu
  have he : ((1-y:ℝ):ℂ) = (1:ℂ)-(y:ℂ) := by push_cast; rfl
  rw [he] at h hgauss
  dsimp [y] at h hgauss
  linarith

private theorem product_envelope {ι : Type*} (s : Finset ι) (f : ι → ℂ) (d : ι → ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (d i)) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, norm_mul,Real.exp_add]
    exact mul_le_mul (h _ (mem_insert_self _ _)) (ih (fun j hj ↦ h _ (mem_insert_of_mem hj)))
      (norm_nonneg _) (Real.exp_pos _).le

/-- A telescoping product bound, retaining the damping from all other factors. -/
theorem product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (d : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (d i)) (hg : ∀ i ∈ s, ‖g i‖ ≤ Real.exp (d i)) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤
      Real.exp (∑ i ∈ s, d i)*(∑ i ∈ s, Real.exp (-d i)*‖f i-g i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs (j) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    have hgs (j) (hj : j ∈ s) := hg j (mem_insert_of_mem hj)
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    let E := Real.exp (∑ j ∈ s, d j)
    let S := ∑ j ∈ s, Real.exp (-d j)*‖f j-g j‖
    rw [prod_insert hi,prod_insert hi,sum_insert hi,sum_insert hi,Real.exp_add]
    change ‖f i*F-g i*G‖ ≤ Real.exp (d i)*E*(Real.exp (-d i)*‖f i-g i‖+S)
    calc
      _ = ‖f i*(F-G)+(f i-g i)*G‖ := by congr 1; ring
      _ ≤ ‖f i*(F-G)‖+‖(f i-g i)*G‖ := norm_add_le _ _
      _ ≤ Real.exp (d i)*(E*S)+‖f i-g i‖*E := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul (hf _ (mem_insert_self _ _)) (ih hfs hgs)
          (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (product_envelope s g d hgs) (norm_nonneg _))
      _ = _ := by rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]; ring

/-- The unscaled bound before (9). Here w i includes the Fourier frequency t. -/
theorem bernoulli_product_error {ι : Type*} (s : Finset ι) (q w : ι → ℝ) (A : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmax : ∀ i ∈ s, q i*(1-q i)*w i^2 ≤ A) :
    let v := fun i ↦ q i*(1-q i)
    let V := ∑ i ∈ s, v i*w i^2
    let M3 := ∑ i ∈ s, v i*w i^3
    let M4 := ∑ i ∈ s, v i*w i^4
    ‖(∏ i ∈ s, centered (q i) (w i))-(Real.exp (-V/2):ℂ)‖ ≤
      Real.exp (-V/2+M4/24+A/2)*(M3/6+A*V/8) := by
  intro v V M3 M4
  let f := fun i ↦ centered (q i) (w i)
  let g := fun i ↦ (Real.exp (-(v i*w i^2)/2):ℂ)
  let d := fun i ↦ -(v i*w i^2)/2 + v i*w i^4/24
  have hv i (hi : i ∈ s) : 0 ≤ v i := mul_nonneg (hq i hi).1 (sub_nonneg.mpr (hq i hi).2)
  have hfv i (hi : i ∈ s) : ‖f i‖ ≤ Real.exp (d i) := by
    simpa [d,v,f,neg_mul] using bernoulli_envelope (q i) (w i) (hq i hi).1 (hq i hi).2 (hw i hi)
  have hgv i (hi : i ∈ s) : ‖g i‖ ≤ Real.exp (d i) := by
    simp only [g,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    apply Real.exp_le_exp.mpr
    dsimp [d]; linarith [mul_nonneg (hv i hi) (sq_nonneg ((w i)^2))]
  have hprod : (∏ i ∈ s, g i) = (Real.exp (-V/2):ℂ) := by
    have hsum : (∑ i ∈ s, -(v i*w i^2)/2) = -V/2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [← hsum,Real.exp_sum,Complex.ofReal_prod]
  have hsumd : (∑ i ∈ s, d i) = -V/2+M4/24 := by
    simp only [d,V,M4,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_neg_distrib]
  have h := product_error s f g d hfv hgv
  rw [hprod,hsumd] at h
  refine h.trans ?_
  rw [Real.exp_add (-V/2+M4/24) (A/2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hrewrite : M3/6+A*V/8 = ∑ i ∈ s, (v i*w i^3/6 + A*(v i*w i^2)/8) := by
    simp only [M3,V,Finset.mul_sum,Finset.sum_div,Finset.sum_add_distrib]
  rw [hrewrite,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hev : -d i ≤ A/2 := by
    dsimp [d]; linarith [hmax i hi, mul_nonneg (hv i hi) (pow_nonneg (hw i hi) 4)]
  have he := bernoulli_gaussian_error (q i) (w i) (hq i hi).1 (hq i hi).2
  rw [abs_of_nonneg (hw i hi)] at he
  have hl : ‖f i-g i‖ ≤ v i*w i^3/6 + A*(v i*w i^2)/8 := by
    have he' : ‖f i-g i‖ ≤ v i*w i^3/6+(v i)^2*w i^4/8 := by
      simpa [f,g,v,neg_div] using he
    refine he'.trans ?_
    have hu := mul_le_mul_of_nonneg_right (hmax i hi)
      (mul_nonneg (hv i hi) (sq_nonneg (w i)))
    change v i*w i^2*(v i*w i^2) ≤ A*(v i*w i^2) at hu
    linarith
  exact mul_le_mul (Real.exp_le_exp.mpr hev) hl (norm_nonneg _) (Real.exp_pos _).le

/-- Formula (9) after inserting the standardized moment bounds (6). -/
theorem normalized_gaussian_error {ι : Type*} (s : Finset ι) (q w : ι → ℝ) (u : ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hV : ∑ i ∈ s, q i*(1-q i)*w i^2 = u^2)
    (h3 : (∑ i ∈ s, q i*(1-q i)*w i^3) ≤ u^3/3)
    (h4 : (∑ i ∈ s, q i*(1-q i)*w i^4) ≤ u^4/8)
    (hm : ∀ i ∈ s, q i*(1-q i)*w i^2 ≤ u^2/64) :
    ‖(∏ i ∈ s, centered (q i) (w i))-(Real.exp (-u^2/2):ℂ)‖ ≤
      Real.exp (-u^2/2)*Real.exp (u^4/192+u^2/128)*(u^3/18+u^4/512) := by
  have h := bernoulli_product_error s q w (u^2/64) hq hw hm
  dsimp only at h
  rw [hV] at h
  refine h.trans ?_
  rw [← Real.exp_add]
  have hn : 0 ≤ ∑ i ∈ s, q i*(1-q i)*w i^3 := Finset.sum_nonneg
    (fun i hi ↦ mul_nonneg (mul_nonneg (hq i hi).1 (sub_nonneg.mpr (hq i hi).2)) (pow_nonneg (hw i hi) 3))
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    (by positivity) (Real.exp_pos _).le

private theorem cosine_prefix (n : ℕ) (t : ℝ) (ht : 0 < t) (htop : t ≤ Real.pi) :
    (∑ k ∈ Finset.range n, Real.cos (((k:ℝ)+1)*t)) ≤ 2/t := by
  have tel (N : ℕ) : 2*Real.sin (t/2)*(∑ k ∈ Finset.range N, Real.cos (((k:ℝ)+1)*t)) =
      Real.sin (((N:ℝ)+1/2)*t)-Real.sin (t/2) := by
    induction N with
    | zero => simp; ring_nf
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      have e1 : ((k:ℝ)+1+1/2)*t = ((k:ℝ)+1)*t+t/2 := by ring
      have e2 : ((k:ℝ)+1/2)*t = ((k:ℝ)+1)*t-t/2 := by ring
      rw [e1,e2,Real.sin_add,Real.sin_sub]; ring
  have hs := Real.mul_le_sin (x := t/2) (by linarith) (by linarith)
  have hs' : t/Real.pi ≤ Real.sin (t/2) := by convert hs using 1; ring
  have h4 : t/4 ≤ Real.sin (t/2) := by
    refine le_trans ?_ hs'
    exact div_le_div_of_nonneg_left ht.le Real.pi_pos Real.pi_lt_four.le
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2*Real.sin (t/2))).mp
  rw [tel n]
  have hbound : 1 ≤ 2*Real.sin (t/2)*(2/t) := by
    calc
      1 ≤ (2*Real.sin (t/2)*2)/t := (le_div_iff₀ ht).2 (by linarith)
      _ = _ := by ring
  linarith [Real.sin_le_one (((n:ℝ)+1/2)*t)]

private theorem abel_upper (f w : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, w (i+1) ≤ w i)
    (hc : ∀ k, (∑ i ∈ range k, f i) ≤ C) :
    (∑ i ∈ range n, w i*f i) ≤ w 0*C := by
  have aux (k : ℕ) : (∑ i ∈ range k, w i*f i)+w k*(C-∑ i ∈ range k, f i) ≤ w 0*C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hr := mul_nonneg (sub_nonneg.mpr (hd k)) (sub_nonneg.mpr (hc (k+1)))
      rw [sum_range_succ] at hr
      rw [sum_range_succ,sum_range_succ]
      linarith
  linarith [aux n, mul_nonneg (hw n) (sub_nonneg.mpr (hc n))]

/-- The far-frequency bound (12) for the four combined decreasing rows. -/
theorem weighted_cosine_damping (w : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (ht : 0 < t) (htop : t ≤ Real.pi) (hw : ∀ i, 0 ≤ w i)
    (hdec : ∀ i, w (i+1) ≤ w i) (hfirst : w 0 ≤ 1) :
    (∑ i ∈ range n, w i)-2/t ≤ ∑ i ∈ range n, w i*(1-Real.cos (((i:ℝ)+1)*t)) := by
  have h := abel_upper (fun i ↦ Real.cos (((i:ℝ)+1)*t)) w (2/t) n hw hdec
    (fun k ↦ cosine_prefix k t ht htop)
  have h' := mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ 2/t)
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  linarith

#print axioms normalized_gaussian_error
#print axioms weighted_cosine_damping
end SubsumCharacteristic
