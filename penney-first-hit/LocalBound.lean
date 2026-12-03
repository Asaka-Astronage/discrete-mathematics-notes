import Mathlib

/-! Window counting and the short-prefix survival estimate, in finite-cardinal
and real-sequence forms. These statements isolate the steps that depend on n. -/
namespace Penney.LocalBound

/-- Iterate one-step lower ratios over a finite interval. -/
theorem iterate_ratio (f : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (s l : ℕ)
    (h : ∀ i, s ≤ i → i < s + l → r * f i ≤ f (i+1)) :
    r^l * f s ≤ f (s+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have prev := ih (fun i hsi hi => h i hsi (by omega))
    calc
      r^(l+1) * f s = r * (r^l * f s) := by ring
      _ ≤ r * f (s+l) := mul_le_mul_of_nonneg_left prev hr
      _ ≤ f (s+l+1) := h (s+l) (by omega) (by omega)

/-- From the last-hit union bound to a survival ratio valid at every length. -/
theorem survival_ratio (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℝ) (r p : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hf : ∀ i, 0 ≤ f i)
    (init : ∀ i < k, f i = 1)
    (loss : ∀ i, k ≤ i → f (i-1) - f i ≤ p * f (i-k))
    (rate : p ≤ (1-r)*r^(k-1)) (j : ℕ) : r * f j ≤ f (j+1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases short : j+1 < k
    · simpa [init _ short, init _ (show j < k by omega)] using hr1
    have meet : j+1-k + (k-1) = j := by omega
    have chain := iterate_ratio f hr (j+1-k) (k-1)
      (fun i _ hi => ih i (by omega))
    rw [meet] at chain
    have hazard := loss (j+1) (by omega)
    simp only [Nat.add_sub_cancel] at hazard
    have h₁ := mul_le_mul_of_nonneg_right rate (hf (j+1-k))
    have h₂ := mul_le_mul_of_nonneg_left chain (sub_nonneg.mpr hr1)
    linarith only [hazard, h₁, h₂]

theorem factorial_five {k : ℕ} (hk : 5 ≤ k) : 30*(k-1) ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    exact (show 30*(n+1-1) ≤ 2*(30*(n-1)) by omega).trans
      (Nat.mul_le_mul (by omega) ih)

/-- Concrete constants used for the avoidance probabilities. -/
theorem survival_constants {k : ℕ} (hk : 5 ≤ k) :
    let F : ℝ := k.factorial
    let r := 1-3/F
    let θ := 1-3*(k-1 : ℕ)/F
    0 < r ∧ r ≤ 1 ∧ 9/10 ≤ θ ∧ θ ≤ r^(k-1) ∧ 2/F ≤ (1-r)*r^(k-1) := by
  dsimp only
  have Fpos : (0:ℝ) < k.factorial := by positivity
  have z := factorial_five hk
  have cap : (30:ℝ)*(k-1 : ℕ) ≤ k.factorial := by exact_mod_cast z
  have minF : (120:ℝ) ≤ k.factorial := by exact_mod_cast (show 120 ≤ k.factorial by omega)
  have small : (3:ℝ)/k.factorial < 1 := (div_lt_one Fpos).mpr (by linarith)
  have zer : (0:ℝ) ≤ 3/k.factorial := by positivity
  have thetaBound : (3:ℝ)*(k-1 : ℕ)/k.factorial ≤ 1/10 :=
    (div_le_iff₀ Fpos).mpr (by linarith)
  have bern := one_add_mul_le_pow (a := -(3/(k.factorial:ℝ)))
    (show -2 ≤ -(3/(k.factorial:ℝ)) by linarith) (k-1)
  have B : 1 - 3*((k-1 : ℕ):ℝ)/k.factorial ≤ (1-(3:ℝ)/k.factorial)^(k-1) := by
    convert bern using 1
    ring
  refine ⟨by linarith, by linarith, by linarith, B, ?_⟩
  calc
    (2:ℝ)/k.factorial = (1-(1-3/k.factorial))*(2/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [B, thetaBound])
      (by linarith only [zer])

/-- Every survival factor arising from an overlap is within a fixed factor
of f(t-1), even when t<k and natural-number subtraction saturates at zero. -/
theorem lookback (f : ℕ → ℝ) {r θ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : 0 < θ) {k : ℕ} (hθr : θ ≤ r^(k-1))
    (hf : ∀ i, 0 ≤ f i) (step : ∀ i, r*f i ≤ f (i+1))
    (t d : ℕ) (hd : 1 ≤ d) (hk : d ≤ k) : f (t-d) ≤ f (t-1)/θ := by
  let s := t-d
  let l := t-1-s
  have endpoints : s+l = t-1 := by dsimp [s, l]; omega
  have len : l ≤ k-1 := by dsimp [s, l]; omega
  have chain := iterate_ratio f hr s l (fun i _ _ => step i)
  rw [endpoints] at chain
  have pw : r^(k-1) ≤ r^l := pow_le_pow_of_le_one hr hr1 len
  apply (le_div_iff₀ hθ).mpr
  calc
    f (t-d) * θ = θ*f s := by ring
    _ ≤ r^l*f s := mul_le_mul_of_nonneg_right (hθr.trans pw) (hf s)
    _ ≤ _ := chain

/-- The local event bound gives strictness at the specified horizon t+k.
w d is the normalized two-window count, e the separated-window error. -/
theorem positive_at_horizon {k t : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ)
    (r θ lead e delta : ℝ) (w : ℕ → ℝ) (I : Finset ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hθ : 0 < θ) (hθr : θ ≤ r^(k-1))
    (hf : ∀ i, 0 ≤ f i) (live : 0 < f (t-1)) (step : ∀ i, r*f i ≤ f (i+1))
    (he : 0 ≤ e) (hw : ∀ d ∈ I, 0 ≤ w d)
    (shifts : ∀ d ∈ I, 1 ≤ d ∧ d ≤ k)
    (localBound : f (t-1)*lead - e*f (t-k) - ∑ d ∈ I, w d*f (t-d) ≤ delta)
    (margin : (e+∑ d ∈ I, w d)/θ < lead) : 0 < delta := by
  let M := f (t-1)/θ
  have errorTerm := mul_le_mul_of_nonneg_left
    (lookback f hr hr1 hθ hθr hf step t k hk le_rfl) he
  have sumBound : (∑ d ∈ I, w d*f (t-d)) ≤ (∑ d ∈ I, w d)*M := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (lookback f hr hr1 hθ hθr hf step t d
      (shifts d hd).1 (shifts d hd).2) (hw d hd)
  have pos := mul_lt_mul_of_pos_left margin live
  have ident : f (t-1)*((e+∑ d ∈ I, w d)/θ) = e*M + (∑ d ∈ I, w d)*M := by
    dsimp [M]; ring
  rw [ident] at pos
  change e*f (t-k) ≤ e*M at errorTerm
  linarith only [localBound, pos, errorTerm, sumBound]

/-- Direct finite-set form of the comparison of lost continuations.
E is survival through t, P through t-1; cut is a hit at t; H is the set
of intervening hits, and adj is the hit at n-1. T indexes their shifts. -/
theorem terminal_comparison {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]
    (E P cut A B H adj : Finset Ω) (T : Finset ι)
    (earlier hit : ι → Finset Ω)
    (saved : E = P \ cut)
    (equalBase : (E ∩ A).card = (E ∩ B).card)
    (hadj : adj ⊆ H) (cover : H ⊆ T.biUnion hit)
    (enlarge : ∀ i ∈ T, E ⊆ earlier i) :
    (((E ∩ B) \ H).card : ℤ) - (((E ∩ A) \ H).card : ℤ) ≥
    ((P ∩ A ∩ adj).card : ℤ) - ((P ∩ A ∩ cut).card : ℤ) -
    ∑ i ∈ T, ((earlier i ∩ B ∩ hit i).card : ℤ) := by
  classical
  have lowerSet : (P ∩ A ∩ adj) \ (P ∩ A ∩ cut) ⊆ E ∩ A ∩ H := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
    rw [saved]
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨⟨⟨hx.1.1.1, fun hc => hx.2 ⟨hx.1.1, hc⟩⟩, hx.1.1.2⟩, hadj hx.1.2⟩
  have upperSet : E ∩ B ∩ H ⊆ T.biUnion (fun i => earlier i ∩ B ∩ hit i) := by
    intro x hx
    simp only [Finset.mem_inter] at hx
    obtain ⟨i, hi, hxhit⟩ := Finset.mem_biUnion.mp (cover hx.2)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨enlarge i hi hx.1.1, hx.1.2⟩, hxhit⟩⟩
  have lowerCount := Finset.card_le_card lowerSet
  have upperCount := (Finset.card_le_card upperSet).trans (Finset.card_biUnion_le)
  have cutCount : ((P ∩ A ∩ adj) ∩ (P ∩ A ∩ cut)).card ≤ (P ∩ A ∩ cut).card :=
    Finset.card_le_card Finset.inter_subset_right
  have partitionA := Finset.card_sdiff_add_card_inter (E ∩ A) H
  have partitionB := Finset.card_sdiff_add_card_inter (E ∩ B) H
  have partitionCut := Finset.card_sdiff_add_card_inter (P ∩ A ∩ adj) (P ∩ A ∩ cut)
  rw [← Nat.cast_sum]
  omega

/-- Upper envelope for the two overlaps at separation d, before the factor
3/2 on the very last term. -/
def weight (k d : ℕ) : ℚ :=
  (d.centralBinom : ℚ) * (k+1).factorial / (k+d).factorial

def envelope (k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (k-3), weight k (i+2)) + (3/2 : ℚ)*weight k (k-1)

def theta (k : ℕ) : ℚ := 1 - 3*(k-1 : ℕ)/(k.factorial : ℚ)
def penalty (k : ℕ) : ℚ := (envelope k + 2*(k+1 : ℕ)/(k.factorial : ℚ))/theta k

theorem weight_falls {k d : ℕ} (hk : 8 ≤ k) (hd : 2 ≤ d) :
    3*weight k (d+1) ≤ weight k d := by
  have a : 6*(2*d+1) ≤ (d+1)*(k+d+1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith
  have h : 3*(d+1).centralBinom ≤ (k+d+1)*d.centralBinom := by
    have z := Nat.mul_le_mul_right d.centralBinom a
    have w := Nat.succ_mul_centralBinom_succ d
    have D : (d+1)*(3*(d+1).centralBinom) ≤ (d+1)*((k+d+1)*d.centralBinom) := by
      nlinarith only [z, w]
    exact Nat.le_of_mul_le_mul_left D (by omega)
  have hc : (3:ℚ)*(d+1).centralBinom ≤ ((k:ℚ)+d+1)*d.centralBinom := by
    exact_mod_cast h
  have D : 0 < (k:ℚ)+d+1 := by positivity
  have H : (3:ℚ)*(d+1).centralBinom/((k:ℚ)+d+1) ≤ d.centralBinom :=
    (div_le_iff₀ D).2 (by linarith only [hc])
  have fac : (0:ℚ) < (k+d).factorial := by positivity
  have F := mul_le_mul_of_nonneg_right H (show (0:ℚ) ≤
    (k+1).factorial / ((k+d).factorial : ℚ) by positivity)
  unfold weight
  rw [show k+(d+1) = (k+d)+1 by omega, Nat.factorial_succ (k+d)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev] at F ⊢
  convert F using 1 <;> ring

theorem geometric_tail (g : ℕ → ℚ) (h : ∀ i, 3*g (i+1) ≤ g i) (m : ℕ) :
    (∑ i ∈ Finset.range m, g i) + (3/2 : ℚ)*g m ≤ (3/2 : ℚ)*g 0 := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith [h i]

theorem envelope_at_most {k : ℕ} (hk : 8 ≤ k) : envelope k ≤ 9/10 := by
  have G := geometric_tail (fun i => weight k (i+2))
    (fun i => weight_falls hk (by omega)) (k-3)
  have reidx : k-3+2 = k-1 := by omega
  simp only [reidx, zero_add] at G
  have hpos : (0:ℚ) < (k+1).factorial := by positivity
  have W : weight k 2 = 6/((k:ℚ)+2) := by
    unfold weight
    rw [show k+2 = (k+1)+1 by omega, Nat.factorial_succ (k+1)]
    norm_num [Nat.centralBinom, Nat.choose]
    field_simp
    ring
  have kr : 8 ≤ (k : ℚ) := by exact_mod_cast hk
  have bound : 6/((k:ℚ)+2) ≤ 3/5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  change (∑ i ∈ Finset.range (k-3), weight k (i+2)) + 3/2 * weight k (k-1) ≤ _
  rw [W] at G
  linarith

theorem factorial_linear {k : ℕ} (hk : 8 ≤ k) : 300*(k+1) ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    exact (show 300 * (n+1+1) ≤ 2*(300*(n+1)) by omega).trans
      (Nat.mul_le_mul (by omega) ih)

theorem uniform_penalty {k : ℕ} (hk : 8 ≤ k) : penalty k < 1 := by
  have T := factorial_linear hk
  have kr : 8 ≤ (k : ℚ) := by exact_mod_cast hk
  have F : (300:ℚ)*(k+1) ≤ k.factorial := by exact_mod_cast T
  have Fpos : (0:ℚ) < k.factorial := by positivity
  have km : ((k-1 : ℕ) : ℚ) = (k:ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have E : (2:ℚ)*((k+1 : ℕ):ℚ)/k.factorial ≤ 1/100 := by
    apply (div_le_iff₀ Fpos).mpr
    push_cast
    linarith
  have Tbound : 99/100 ≤ theta k := by
    unfold theta
    rw [km]
    have : (3:ℚ)*(k-1)/k.factorial ≤ 1/100 := (div_le_iff₀ Fpos).mpr (by linarith)
    linarith
  unfold penalty
  apply (div_lt_iff₀ (show 0 < theta k by linarith)).mpr
  linarith [envelope_at_most hk]

theorem penalty_seven : penalty 7 = 39758/39897 := by native_decide
theorem penalty_six : penalty 6 = 9442/7755 := by native_decide
theorem penalty_five : penalty 5 = 1279/756 := by native_decide

end Penney.LocalBound

#print axioms Penney.LocalBound.positive_at_horizon
#print axioms Penney.LocalBound.uniform_penalty
