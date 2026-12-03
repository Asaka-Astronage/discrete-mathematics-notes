import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Checked algebraic parts of the proof, with the status of the analytic and
finite inputs made explicit in the final reduction theorem. -/

open Finset Polynomial
open scoped BigOperators

namespace Subsum

def mult (n i : ℕ) : ℕ := if i ≤ n then Nat.log 2 (n / i) + 1 else 0

theorem mult_half (n i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    mult n i = 1 + mult (n / 2) i := by
  have hdiv : n / i / 2 = n / 2 / i := by
    simp only [Nat.div_div_eq_div_mul, Nat.mul_comm i 2]
  by_cases h : i ≤ n / 2
  · have h2 : 2 ≤ n / i := (Nat.le_div_iff_mul_le hi).2 (by
      have ht := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 h
      simpa [Nat.mul_comm] using ht)
    simp only [mult, hin, h, ↓reduceIte]
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h2, hdiv]
    omega
  · have h2 : n / i < 2 := by
      apply (Nat.div_lt_iff_lt_mul hi).2
      have ht : n < i * 2 := by omega
      simpa [Nat.mul_comm] using ht
    simp [mult, hin, h, Nat.log_of_lt h2]

noncomputable def factor (k : ℕ) : ℝ[X] := 1 + X^(k+1)
noncomputable def row (n : ℕ) : ℝ[X] := ∏ k ∈ range n, factor k
noncomputable def den (n : ℕ) : ℝ[X] := ∏ k ∈ range n, (factor k)^(mult n (k+1))

theorem padded_den (n t : ℕ) (ht : n ≤ t) :
    (∏ k ∈ range t, (factor k)^(mult n (k+1))) = den n := by
  symm
  apply Finset.prod_subset (Finset.range_mono ht)
  intro k _ hk
  have h : ¬ k+1 ≤ n := by simpa only [mem_range, Nat.succ_le_iff] using hk
  simp [mult, h]

theorem den_half (n : ℕ) : den n = row n * den (n/2) := by
  change (∏ k ∈ range n, (factor k)^(mult n (k+1))) = _
  rw [← padded_den (n/2) n (by omega), row, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  rw [mult_half n (k+1) (by omega) (by simpa only [mem_range, Nat.succ_le_iff] using hk),
    pow_add, pow_one]

noncomputable def block (n : ℕ) : ℝ[X] :=
  row n * row (n/2) * row (n/4) * row (n/8)

theorem den_block (n : ℕ) : den n = block n * den (n/16) := by
  calc
    den n = row n * den (n/2) := den_half n
    _ = row n * (row (n/2) * den (n/4)) := by
      rw [den_half (n/2)]; simp [Nat.div_div_eq_div_mul]
    _ = row n * (row (n/2) * (row (n/4) * den (n/8))) := by
      rw [den_half (n/4)]; simp [Nat.div_div_eq_div_mul]
    _ = block n * den (n/16) := by
      rw [den_half (n/8)]; simp [block, Nat.div_div_eq_div_mul, mul_assoc]

noncomputable def entry (P : ℝ[X]) (r c : ℕ) : ℝ :=
  if r ≤ c then P.coeff (c-r) else 0

def TP2 (P : ℝ[X]) : Prop :=
  ∀ r r' c c' : ℕ, r < r' → c < c' →
    entry P r c' * entry P r' c ≤ entry P r c * entry P r' c'

theorem entry_mul (P Q : ℝ[X]) (r c N : ℕ) (hc : c < N) :
    entry (P*Q) r c = ∑ k ∈ range N, entry P r k * entry Q k c := by
  by_cases hrc : r ≤ c
  · have hsub : Ico r (c+1) ⊆ range N := by
      intro k hk
      simp only [mem_Ico] at hk
      simp only [mem_range]; omega
    have hsum : (∑ k ∈ Ico r (c+1), entry P r k * entry Q k c) =
        ∑ k ∈ range N, entry P r k * entry Q k c := by
      apply Finset.sum_subset hsub
      intro k _ hk
      simp only [mem_Ico, not_and_or] at hk
      rcases hk with hk|hk
      · simp [entry, hk]
      · have : ¬ k ≤ c := by omega
        simp [entry, this]
    rw [← hsum, Finset.sum_Ico_eq_sum_range]
    have he : c+1-r = (c-r)+1 := by omega
    rw [he]
    simp only [entry, hrc, ↓reduceIte, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j)]
    apply sum_congr rfl
    intro k hk
    have hk' : k < (c-r)+1 := mem_range.mp hk
    have h1 : r ≤ r+k := by omega
    have h2 : r+k ≤ c := by omega
    have h3 : c - (r+k) = c-r-k := by omega
    simp [h1, h2, h3]
  · rw [entry, ite_eq_right_iff.mpr (by simp [hrc])]
    symm
    apply sum_eq_zero
    intro k _
    by_cases h : r ≤ k
    · have : ¬ k ≤ c := by omega
      simp [entry, this]
    · simp [entry, h]

/-- The two-by-two Cauchy–Binet inequality, written as a double sum. -/
theorem minor_sum (s : Finset ℕ) (a b c d : ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ (a i*b j-a j*b i)*(c i*d j-c j*d i)) :
    (∑ i ∈ s, a i*d i)*(∑ i ∈ s, b i*c i) ≤
      (∑ i ∈ s, a i*c i)*(∑ i ∈ s, b i*d i) := by
  have nonneg := Finset.sum_nonneg (s := s) (fun i hi ↦
    Finset.sum_nonneg (s := s) (fun j hj ↦ h i hi j hj))
  have factor (f g : ℕ → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, f i * g j) = (∑ i ∈ s, f i)*(∑ j ∈ s, g j) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have ident (i j : ℕ) :
      (a i*b j-a j*b i)*(c i*d j-c j*d i) =
      (a i*c i)*(b j*d j) + (b i*d i)*(a j*c j)
       - (a i*d i)*(b j*c j) - (b i*c i)*(a j*d j) := by ring
  simp_rw [ident, Finset.sum_sub_distrib, Finset.sum_add_distrib] at nonneg
  rw [factor, factor, factor, factor] at nonneg
  linarith

theorem tp2_mul {P Q : ℝ[X]} (hp : TP2 P) (hq : TP2 Q) : TP2 (P*Q) := by
  intro r r' c c' hr hc
  rw [entry_mul P Q r c' (c'+1) (by omega),
      entry_mul P Q r' c (c'+1) (by omega),
      entry_mul P Q r c (c'+1) (by omega),
      entry_mul P Q r' c' (c'+1) (by omega)]
  apply minor_sum
  intro i _ j _
  rcases lt_trichotomy i j with hij|hij|hij
  · exact mul_nonneg (sub_nonneg.mpr (hp r r' i j hr hij))
        (sub_nonneg.mpr (by simpa [mul_comm] using hq i j c c' hij hc))
  · simp [hij]
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hp r r' j i hr hij))
        (sub_nonpos.mpr (by simpa [mul_comm] using hq j i c c' hij hc))

def LC (P : ℝ[X]) : Prop :=
  ∀ k : ℕ, P.coeff k * P.coeff (k+2) ≤ P.coeff (k+1)^2

def PositiveSupport (P : ℝ[X]) : Prop :=
  ∀ k ≤ P.natDegree, 0 < P.coeff k

private theorem coeff_nonneg {P : ℝ[X]} (h : PositiveSupport P) (k : ℕ) :
    0 ≤ P.coeff k := by
  by_cases hk : k ≤ P.natDegree
  · exact (h k hk).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem entry_nonneg {P : ℝ[X]} (h : PositiveSupport P) (r c : ℕ) :
    0 ≤ entry P r c := by
  unfold entry
  split_ifs
  · exact coeff_nonneg h _
  · rfl

noncomputable def ratio (P : ℝ[X]) (k : ℕ) : ℝ := P.coeff (k+1)/P.coeff k

private theorem ratio_anti {P : ℝ[X]} (hp : PositiveSupport P) (hl : LC P)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.natDegree) : ratio P j ≤ ratio P i := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    by_cases heq : i = j+1
    · simp [heq]
    · have hstep : ratio P (j+1) ≤ ratio P j := by
        apply (div_le_div_iff₀ (hp _ hj) (hp j (by omega))).2
        simpa [pow_two, mul_comm] using hl j
      exact hstep.trans (ih (by omega) (by omega))

private theorem recover {P : ℝ[X]} (hp : PositiveSupport P) (k : ℕ) (hk : k ≤ P.natDegree) :
    P.coeff k * ratio P k = P.coeff (k+1) := by
  unfold ratio
  field_simp [(hp _ hk).ne']

private theorem gap_minor {P : ℝ[X]} (hp : PositiveSupport P) (hl : LC P)
    (k e d : ℕ) (hd : k+d+e ≤ P.natDegree) :
    P.coeff k * P.coeff (k+d+e) ≤ P.coeff (k+d)*P.coeff (k+e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hr := ratio_anti hp hl (i := k+d) (j := k+d+e) (by omega) (by omega)
    have hnon : 0 ≤ ratio P (k+d+e) := div_nonneg (coeff_nonneg hp _) (coeff_nonneg hp _)
    have h := mul_le_mul (ih (by omega)) hr hnon
      (mul_nonneg (coeff_nonneg hp _) (coeff_nonneg hp _))
    have eq₁ := recover hp (k+d+e) (by omega)
    have eq₂ := recover hp (k+d) (by omega)
    have hi : k+(d+1)+e = (k+d+e)+1 := by omega
    rw [hi, ← eq₁, show k+(d+1) = (k+d)+1 by omega, ← eq₂]
    linarith only [h]

theorem tp2_of_lc {P : ℝ[X]} (hp : PositiveSupport P) (hl : LC P) : TP2 P := by
  intro r r' c c' hr hc
  by_cases h : r' ≤ c
  · have h1 : r ≤ c' := by omega
    have h2 : r ≤ c := by omega
    have h3 : r' ≤ c' := by omega
    simp only [entry, h, h1, h2, h3, ↓reduceIte]
    by_cases hd : c'-r ≤ P.natDegree
    · have e1 : c-r'+(r'-r) = c-r := by omega
      have e2 : c-r'+(c'-c) = c'-r' := by omega
      have e3 : c-r'+(r'-r)+(c'-c) = c'-r := by omega
      have hin := gap_minor hp hl (c-r') (c'-c) (r'-r) (by omega)
      rwa [e1, show c-r+(c'-c) = c'-r by omega, e2, mul_comm (P.coeff (c-r'))] at hin
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < c'-r), zero_mul]
      exact mul_nonneg (coeff_nonneg hp _) (coeff_nonneg hp _)
  · have hzero : entry P r' c = 0 := by simp [entry, h]
    rw [hzero, mul_zero]
    exact mul_nonneg (entry_nonneg hp _ _) (entry_nonneg hp _ _)

theorem lc_of_tp2 {P : ℝ[X]} (hp : TP2 P) : LC P := by
  intro k
  have h := hp 0 1 (k+1) (k+2) (by omega) (by omega)
  simpa [entry, pow_two, mul_comm] using h

def Allowed (n : ℕ) : Prop := n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7

/-- The finite base and the four-layer theorem of the written proof imply
the conjecture with its original quantifiers. These two inputs are hypotheses. -/
theorem classification_of_base_and_blocks
    (base : ∀ n, 1 ≤ n → n ≤ 512 → Allowed n → PositiveSupport (den n) ∧ LC (den n))
    (large : ∀ n, 513 ≤ n → PositiveSupport (block n) ∧ LC (block n))
    (n : ℕ) (hn : 1 ≤ n) (ha : Allowed n) : LC (den n) := by
  apply lc_of_tp2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 512
    · exact tp2_of_lc (base n hn hs ha).1 (base n hn hs ha).2
    · have hlarge := large n (by omega)
      have hchild : Allowed (n/16) := by unfold Allowed; omega
      rw [den_block]
      exact tp2_mul (tp2_of_lc hlarge.1 hlarge.2)
        (ih (n/16) (by omega) (by omega) hchild)

/-- Natural-number coefficient update, with no polynomial computation in the evaluator. -/
def copies (i : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => f j
  | a+1, j => copies i f a j + if i ≤ j then copies i f a (j-i) else 0

def table (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j=0 then 1 else 0
  | t+1, j => copies (t+1) (table n t) (mult n (t+1)) j

private theorem copies_correct (P : ℝ[X]) (f : ℕ → ℕ)
    (hf : ∀ k, P.coeff k = (f k : ℝ)) (i a j : ℕ) :
    (P*(1+X^i)^a).coeff j = (copies i f a j : ℝ) := by
  induction a generalizing j with
  | zero => simpa [copies] using hf j
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', copies, Nat.cast_add, ih]
    split_ifs <;> simp [ih]

theorem table_correct (n t j : ℕ) :
    (∏ k ∈ range t, factor k ^ mult n (k+1)).coeff j = (table n t j : ℝ) := by
  induction t generalizing j with
  | zero => simp [table, Polynomial.coeff_one, apply_ite Nat.cast]
  | succ t ih =>
    rw [prod_range_succ]
    exact copies_correct _ _ ih (t+1) (mult n (t+1)) j

theorem den_coeff_table (n j : ℕ) : (den n).coeff j = (table n n j : ℝ) :=
  table_correct n n j

private theorem fails_at {n j : ℕ}
    (h : table n n (j+1)^2 < table n n j * table n n (j+2)) : ¬LC (den n) := by
  intro hl
  have hle := hl j
  simp only [den_coeff_table] at hle
  exact (not_lt_of_ge hle) (by exact_mod_cast h)

theorem four_exceptions :
    ¬LC (den 3) ∧ ¬LC (den 5) ∧ ¬LC (den 6) ∧ ¬LC (den 7) := by
  exact ⟨fails_at (j := 1) (by decide), fails_at (j := 4) (by decide),
    fails_at (j := 1) (by decide), fails_at (j := 1) (by decide)⟩

#print axioms den_block
#print axioms classification_of_base_and_blocks
#print axioms four_exceptions

end Subsum
