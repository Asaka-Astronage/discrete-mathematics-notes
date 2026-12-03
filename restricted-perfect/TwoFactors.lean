import Mathlib

namespace RestrictedPerfect

/-- 1 + p + ... + p^k. -/
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geom p k + p ^ (k + 1)

/-- The local sum for exponent ℓ+k, including the divisor 1. -/
def localSum (p ℓ k : ℕ) : ℕ := 1 + p ^ ℓ * geom p k

lemma one_le_geom (p k : ℕ) : 1 ≤ geom p k := by
  induction k with
  | zero => simp [geom]
  | succ k ih => simp only [geom]; omega

lemma geom_two (k : ℕ) : geom 2 k + 1 = 2 ^ (k+1) := by
  induction k with
  | zero => decide
  | succ k ih => simp only [geom, pow_succ] at *; omega

lemma local_coprime (p ℓ k : ℕ) (h : 0 < ℓ) :
    Nat.Coprime p (localSum p ℓ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have eq : localSum p (d+1) k = p*(p^d*geom p k) + 1 := by
    simp only [localSum, pow_succ]
    ring
  rw [eq, Nat.coprime_mul_left_add_right]
  simp

lemma swap_coprime_factors {r s d z : ℕ} (h : r*s = d*z)
    (h₁ : Nat.Coprime r d) (h₂ : Nat.Coprime z s) (hz : 0 < z) :
    r = z ∧ s = d := by
  have hr : r ∣ d*z := h ▸ dvd_mul_right r s
  have hzs : z ∣ r*s := h.symm ▸ dvd_mul_left z d
  have he : r = z := Nat.dvd_antisymm (h₁.dvd_of_dvd_mul_left hr)
    (h₂.dvd_of_dvd_mul_right hzs)
  refine ⟨he, ?_⟩
  rw [he, Nat.mul_comm d z] at h
  exact Nat.eq_of_mul_eq_mul_left hz h

/-- The even two-prime case after applying Gaber's local product formula.
    k and j are the two nonnegative offsets from the threshold ℓ. -/
theorem two_full_factors (p ℓ k j : ℕ) (hp : 2 < p) (hℓ : 2 ≤ ℓ) :
    localSum 2 ℓ k * localSum p ℓ j ≠ 2^(ℓ+k+1) * p^(ℓ+j) := by
  intro h
  have pos : 0 < p^(ℓ+j) := by positivity
  have h₁ := Nat.Coprime.pow_right (ℓ+k+1) (local_coprime 2 ℓ k (by omega)).symm
  have h₂ := Nat.Coprime.pow_left (ℓ+j) (local_coprime p ℓ j (by omega))
  obtain ⟨hr, hs⟩ := swap_coprime_factors h h₁ h₂ pos
  have hgeo := geom_two k
  have total : localSum 2 ℓ k + 2^ℓ = 2^(ℓ+k+1) + 1 := by
    rw [Nat.add_assoc, pow_add, ← hgeo]
    simp only [localSum]
    ring
  rw [hr, ← hs] at total
  have four : 4 ≤ (2:ℕ)^ℓ := (Nat.pow_le_pow_right (by decide : 0 < 2) hℓ)
  have cmp : (2:ℕ)^ℓ ≤ p^ℓ := Nat.pow_le_pow_left (by omega) _
  cases j with
  | zero =>
    simp [localSum, geom] at total
    omega
  | succ j =>
    have hgeom := one_le_geom p j
    have left : p^ℓ ≤ p^ℓ * geom p j := Nat.le_mul_of_pos_right _ (by omega)
    simp only [localSum, geom, Nat.pow_add] at total
    nlinarith

end RestrictedPerfect
