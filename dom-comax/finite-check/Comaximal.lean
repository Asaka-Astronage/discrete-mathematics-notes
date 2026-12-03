import Mathlib

/-! Strict log-concavity of the domination coefficients of the co-maximal graph.
Vertices are represented by their least nonnegative residues. -/
namespace Comaximal

open Finset

/-- Number of k-sets meeting a distinguished set of n-m vertices. -/
def L (n m k : ℕ) : ℕ := n.choose k - m.choose k

private theorem disjoint_choices (n u k : ℕ) :
    n.choose u * (n-u).choose k = n.choose k * (n-k).choose u := by
  have h₁ := Nat.choose_mul (n := n) (k := u+k) (s := u) (by omega)
  have h₂ := Nat.choose_mul (n := n) (k := u+k) (s := k) (by omega)
  rw [Nat.choose_symm_add] at h₁
  simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using h₁.symm.trans h₂

private theorem base_scaled (n u k : ℕ) :
    n.choose u * L n (n-u) k = n.choose k * L n (n-k) u := by
  unfold L
  rw [Nat.mul_sub, Nat.mul_sub, disjoint_choices n u k, Nat.mul_comm (n.choose u)]

private theorem population_concave (n u k : ℕ) (hu : 0 < u) (hk : k+2 ≤ n) :
    L n (n-k) u * L n (n-(k+2)) u ≤ L n (n-(k+1)) u ^ 2 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  let r := n - (k+2)
  have hn0 : n-k = r+2 := by dsimp [r]; omega
  have hn1 : n-(k+1) = r+1 := by dsimp [r]; omega
  change L n (n-k) (v+1) * L n r (v+1) ≤ L n (n-(k+1)) (v+1) ^ 2
  rw [hn0, hn1]
  have hbig := Nat.choose_le_choose (v+1) (show r+2 ≤ n by omega)
  have hp := Nat.choose_succ_succ' (r+1) v
  have hq := Nat.choose_succ_succ' r v
  change (r+2).choose (v+1) = (r+1).choose v + (r+1).choose (v+1) at hp
  have hmono : r.choose v ≤ (r+1).choose v := Nat.choose_le_succ r v
  have hsmall := Nat.choose_le_choose (v+1) (show r ≤ n by omega)
  have hmid := Nat.choose_le_choose (v+1) (show r+1 ≤ n by omega)
  have hc : L n (r+2) (v+1) + L n r (v+1) ≤ 2 * L n (r+1) (v+1) := by
    unfold L
    omega
  have hR : (L n (r+2) (v+1) : ℝ) + L n r (v+1) ≤ 2 * L n (r+1) (v+1) := by
    exact_mod_cast hc
  have hsq := sq_le_sq' (show -(2 * (L n (r+1) (v+1) : ℝ)) ≤
      L n (r+2) (v+1) + L n r (v+1) by
        exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)) hR
  exact_mod_cast (show (L n (r+2) (v+1) : ℝ) * L n r (v+1) ≤
      L n (r+1) (v+1) ^ 2 by
    nlinarith [sq_nonneg ((L n (r+2) (v+1) : ℝ) - L n r (v+1))])

private theorem binomial_margin (n k : ℕ) :
    (k+2) * (n.choose k * n.choose (k+2)) ≤ (k+1) * (n.choose (k+1))^2 := by
  have h₁ := Nat.choose_succ_right_eq n k
  have h₂ := Nat.choose_succ_right_eq n (k+1)
  calc
    _ = n.choose (k+1) * (n.choose k * (n-(k+1))) := by
      calc
        _ = n.choose k * (n.choose (k+2) * (k+2)) := by ring
        _ = _ := by rw [show n.choose (k+2) * (k+2) = _ from h₂]; ring
    _ ≤ n.choose (k+1) * (n.choose k * (n-k)) := by gcongr; omega
    _ = _ := by rw [← h₁]; ring

private theorem base_margin (n u k : ℕ) (hu : 0 < u) (hun : u ≤ n) (hk : k+2 ≤ n) :
    (k+2) * (L n (n-u) k * L n (n-u) (k+2)) ≤ (k+1) * (L n (n-u) (k+1))^2 := by
  let b := n.choose u
  have hb : 0 < b * b := Nat.mul_pos (Nat.choose_pos hun) (Nat.choose_pos hun)
  apply Nat.le_of_mul_le_mul_left (c := b*b) _ hb
  have hs (j : ℕ) : b * L n (n-u) j = n.choose j * L n (n-j) u := base_scaled n u j
  calc
    _ = (k+2) * ((b * L n (n-u) k) * (b * L n (n-u) (k+2))) := by ring
    _ = ((k+2) * (n.choose k * n.choose (k+2))) *
        (L n (n-k) u * L n (n-(k+2)) u) := by rw [hs, hs]; ring
    _ ≤ ((k+1) * (n.choose (k+1))^2) * (L n (n-(k+1)) u)^2 :=
      Nat.mul_le_mul (binomial_margin n k) (population_concave n u k hu hk)
    _ = (k+1) * (b * L n (n-u) (k+1))^2 := by rw [hs]; ring
    _ = _ := by ring

/-- The first two terms in the Vandermonde expansion. -/
private theorem two_terms (M v j : ℕ) :
    M.choose (j+1) + v * M.choose j ≤ (M+v).choose (j+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hadd : M + (v+1) = (M+v)+1 := by omega
    have hmono := Nat.choose_le_choose j (show M ≤ M+v by omega)
    rw [hadd, Nat.choose_succ_succ']
    calc
      _ = (M.choose (j+1) + v * M.choose j) + M.choose j := by ring
      _ ≤ _ := by omega

private theorem three_terms (M v j : ℕ) :
    M.choose (j+2) + v * M.choose (j+1) + v.choose 2 * M.choose j ≤
      (M+v).choose (j+2) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have ht := two_terms M v j
    have hadd : M + (v+1) = (M+v)+1 := by omega
    have hc : (v+1).choose 2 = v + v.choose 2 := by
      simpa using Nat.choose_succ_succ' v 1
    rw [hadd, show ((M+v)+1).choose (j+2) =
        (M+v).choose (j+1) + (M+v).choose (j+2) from Nat.choose_succ_succ' _ _, hc]
    calc
      _ = (M.choose (j+2) + v * M.choose (j+1) + v.choose 2 * M.choose j) +
          (M.choose (j+1) + v * M.choose j) := by ring
      _ ≤ _ := by omega

/-- The upper endpoint exceeds the lower by at most L / (2(t+1)). -/
private theorem perturbation (M u t : ℕ) (hu : 4 ≤ u) (hv : 2*(M+1) ≤ (u+1).choose 2) :
    2*(t+1) * L (M+1+u) M t ≤ (2*(t+1)+1) * L (M+1+u) (M+1) t := by
  cases t with
  | zero => simp [L]
  | succ s =>
    have hsum : L (M+1+u) M (s+1) = L (M+1+u) (M+1) (s+1) + M.choose s := by
      unfold L
      have h₁ := Nat.choose_le_choose (s+1) (show M+1 ≤ M+1+u by omega)
      have h₂ := Nat.choose_succ_succ' M s
      omega
    suffices he : 2*(s+2) * M.choose s ≤ L (M+1+u) (M+1) (s+1) by
      rw [hsum]
      nlinarith only [he]
    cases s with
    | zero => simp [L]; omega
    | succ j =>
      have hrec := Nat.choose_succ_right_eq M j
      have hpair : 2*(j+1) * M.choose (j+1) ≤ (u+1).choose 2 * M.choose j := by
        calc
          _ = 2 * (M.choose j * (M-j)) := by rw [← hrec]; ring
          _ ≤ 2 * (M.choose j * (M+1)) := by gcongr; omega
          _ = (2*(M+1)) * M.choose j := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hv
      have ht := three_terms M (u+1) j
      rw [show M+(u+1) = M+1+u by omega] at ht
      have hsingle := Nat.mul_le_mul_right (M.choose (j+1)) hu
      unfold L
      change 2*(j+1+2) * M.choose (j+1) ≤ (M+1+u).choose (j+2) - (M+1).choose (j+2)
      apply Nat.le_sub_of_add_le
      rw [show (M+1).choose (j+2) = M.choose (j+1) + M.choose (j+2) from
        Nat.choose_succ_succ' _ _]
      nlinarith only [hpair, ht, hsingle]

private theorem base_positive {n m k : ℕ} (hm : m < n) (hk : 0 < k) (hkn : k ≤ n) :
    0 < L n m k := by
  have hmono := Nat.choose_le_choose k (show m ≤ n-1 by omega)
  have hpos := Nat.choose_pos (show k-1 ≤ n-1 by omega)
  have hpas := Nat.choose_eq_choose_pred_add (n := n) (k := k) (by omega) hk
  unfold L
  omega

/-- All choices of coefficients between the two endpoints are strictly log-concave. -/
private theorem separated (n m u k : ℕ) (hm : 0 < m) (hn : n = m+u)
    (hu : 4 ≤ u) (hv : 2*m ≤ (u+1).choose 2) (hk : k+2 ≤ n) :
    L n (m-1) k * L n (m-1) (k+2) < L n m (k+1)^2 := by
  have hP (j : ℕ) : 2*(j+1) * L n (m-1) j ≤ (2*(j+1)+1) * L n m j := by
    convert perturbation (m-1) u j hu (by simpa [Nat.sub_add_cancel hm] using hv) using 1 <;>
      simp [Nat.sub_add_cancel hm, hn]
  have hB := base_margin n u k (by omega) (by omega) hk
  rw [show n-u = m by omega] at hB
  have hprod := Nat.mul_le_mul (hP k) (hP (k+2))
  have hpos := base_positive (m := m) (k := k+1) (n := n) (by omega) (by omega) (by omega)
  -- The difference 4(k+2)(k+3) - (2k+3)(2k+7) is 3.
  let a := L n m k * L n m (k+2)
  let b := L n (m-1) k * L n (m-1) (k+2)
  let c := L n m (k+1)^2
  have hp : (2*(k+1))*(2*(k+3))*b ≤ (2*(k+1)+1)*(2*(k+3)+1)*a := by
    dsimp [a,b]
    nlinarith only [hprod]
  have hb : (k+2)*a ≤ (k+1)*c := hB
  have hc : 0 < c := by dsimp [c]; positivity
  change b < c
  by_contra! h
  have bad := Nat.mul_le_mul_left ((2*(k+1))*(2*(k+3))) h
  have hp' := Nat.mul_le_mul_left (k+2) (bad.trans hp)
  have hb' := Nat.mul_le_mul_left ((2*(k+1)+1)*(2*(k+3)+1)) hb
  nlinarith only [hp', hb', hc, Nat.mul_le_mul_left k (show 0 ≤ c by omega)]

/-- Strip a prime; when that prime is 2 ensure another 2 remains. -/
private theorem strip_prime (n : ℕ) (hn : 64 ≤ n) :
    ∃ p m, n = p*m ∧ p.Prime ∧ (p = 2 → p ∣ m) := by
  by_cases h₂ : 2 ∣ n
  · obtain ⟨l, hl⟩ := h₂
    by_cases h₄ : 2 ∣ l
    · exact ⟨2, l, hl, Nat.prime_two, fun _ => h₄⟩
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := l) (by omega)
      have hne : p ≠ 2 := fun e => h₄ (e ▸ hd)
      obtain ⟨s, hs⟩ := hd
      exact ⟨p, 2*s, by rw [hl, hs]; ring, hp, fun e => (hne e).elim⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hne : p ≠ 2 := fun e => h₂ (e ▸ hd)
    obtain ⟨m, hm⟩ := hd
    exact ⟨p, m, hm, hp, fun e => (hne e).elim⟩

private def gain (p m : ℕ) := if p ∣ m then p else p-1

private theorem totient_step (p m : ℕ) (hp : p.Prime) :
    (p*m).totient = gain p m * m.totient := by
  by_cases hd : p ∣ m
  · simpa [gain, hd] using Nat.totient_mul_of_dvd hd
  · simpa [gain, hd] using Nat.totient_mul_of_prime_of_not_dvd hp hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_totients :
    ∀ m : Fin 64, (m : ℕ) ≤ 2*(m : ℕ).totient^2 ∧
      ∀ p : Fin 11, (p : ℕ).Prime → 64 ≤ (p : ℕ)*(m : ℕ) →
        4*((p : ℕ)*(m : ℕ)) ≤ (gain p m * (m : ℕ).totient)^2 := by decide

private theorem large_totient (n : ℕ) (hn : 64 ≤ n) : 4*n ≤ n.totient^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p, m, heq, hp, htwo⟩ := strip_prime n hn
    have hp₂ := hp.two_le
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at heq; omega
    have hmn : m < n := heq ▸ (by nlinarith [Nat.mul_le_mul_right m hp₂])
    rw [heq, totient_step p m hp, mul_pow]
    have hminus : p-1 ≤ gain p m := by unfold gain; split <;> omega
    have hg : p ≤ (gain p m)^2 := by
      by_cases hp2 : p = 2
      · rw [show gain p m = p by simp [gain, htwo hp2], hp2]
        decide
      · have hgap : 2 ≤ p-1 := by omega
        nlinarith [Nat.mul_le_mul hgap hminus, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    by_cases hml : 64 ≤ m
    · have h := Nat.mul_le_mul hg (ih m hmn hml)
      nlinarith only [h]
    · let mf : Fin 64 := ⟨m, by omega⟩
      by_cases hpl : 11 ≤ p
      · have hgap : 10 ≤ p-1 := by omega
        have hg8 : 8*p ≤ (gain p m)^2 := by
          have hsq := Nat.mul_self_le_mul_self hminus
          have hprod := Nat.mul_le_mul_left (p-1) hgap
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        have hsmall : m ≤ 2*m.totient^2 := (small_totients mf).1
        calc
          _ ≤ 4*(p*(2*m.totient^2)) := by gcongr
          _ = (8*p)*m.totient^2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hg8
      · have hp0 : p < 11 := by omega
        simpa [mf, mul_pow] using (small_totients mf).2 ⟨p, hp0⟩ hp (heq ▸ hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_indices :
    ∀ i : Fin 64, 2 ≤ (i : ℕ) →
      ¬(4 ≤ (i : ℕ).totient ∧ 2*(i-(i : ℕ).totient : ℕ) ≤ ((i : ℕ).totient+1).choose 2) →
      ∀ j : Fin 64, (j : ℕ)+2 ≤ (i : ℕ) →
        L i (i-(i : ℕ).totient-1 : ℕ) j * L i (i-(i : ℕ).totient-1 : ℕ) (j+2 : ℕ) <
          L i (i-(i : ℕ).totient : ℕ) (j+1 : ℕ)^2 := by
  unfold L
  rw [Nat.choose_eq_fast_choose]
  decide

private theorem all_separated (n k : ℕ) (hn : 2 ≤ n) (hk : k+2 ≤ n) :
    L n (n-n.totient-1) k * L n (n-n.totient-1) (k+2) <
      L n (n-n.totient) (k+1)^2 := by
  have hu := Nat.totient_lt n (by omega)
  by_cases hg : 4 ≤ n.totient ∧ 2*(n-n.totient) ≤ (n.totient+1).choose 2
  · exact separated n (n-n.totient) n.totient k (by omega) (by omega) hg.1 hg.2 hk
  have hsmall : n < 64 := by
    by_contra! hlarge
    have he := large_totient n hlarge
    have hfour : 4 ≤ n.totient := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self (show n.totient ≤ 3 by omega)]
    have htwo := Nat.choose_succ_right_eq (n.totient+1) 1
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at htwo
    have hmn := Nat.sub_le n n.totient
    exact hg ⟨hfour, by nlinarith only [he, htwo, hmn]⟩
  exact small_indices ⟨n, hsmall⟩ hn hg ⟨k, by omega⟩ hk

/-- The external-neighbor definition on the representatives 0,...,n-1.
The condition a ∉ S already makes each candidate b ∈ S distinct from a. -/
def Dominates (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ range n, a ∉ S → ∃ b ∈ S, n.Coprime (a.gcd b)

noncomputable def d (n k : ℕ) : ℕ := by
  classical
  exact (((range n).powersetCard k).filter (Dominates n)).card

private theorem hitting_count (V U : Finset ℕ) (hU : U ⊆ V) (k : ℕ) :
    ((V.powersetCard k).filter (fun S => ¬Disjoint S U)).card =
      L V.card (V.card-U.card) k := by
  classical
  have avoid : (V.powersetCard k).filter (fun S => Disjoint S U) = (V \ U).powersetCard k := by
    ext S
    simp only [mem_filter, mem_powersetCard, disjoint_left]
    constructor
    · rintro ⟨⟨hSV, hcard⟩, hdis⟩
      exact ⟨fun a ha => mem_sdiff.mpr ⟨hSV ha, hdis ha⟩, hcard⟩
    · rintro ⟨hSD, hcard⟩
      exact ⟨⟨fun a ha => (mem_sdiff.mp (hSD ha)).1, hcard⟩,
        fun a ha => (mem_sdiff.mp (hSD ha)).2⟩
  have hc := card_filter_add_card_filter_not (s := V.powersetCard k) (fun S => Disjoint S U)
  rw [avoid, card_powersetCard, card_sdiff_of_subset hU, card_powersetCard] at hc
  unfold L
  omega

private theorem bounds (n k : ℕ) (hn : 2 ≤ n) :
    L n (n-n.totient) k ≤ d n k ∧ d n k ≤ L n (n-n.totient-1) k := by
  classical
  let V := range n
  let U := V.filter (fun a => n.Coprime a)
  have hu : U ⊆ V := filter_subset _ _
  have hv : V.card = n := card_range _
  have huc : U.card = n.totient := (Nat.totient_eq_card_coprime n).symm
  have h0v : 0 ∈ V := mem_range.mpr (by omega)
  have h0u : 0 ∉ U := by
    simp [U, show n ≠ 1 by omega]
  have hin : insert 0 U ⊆ V := insert_subset h0v hu
  have hlow := hitting_count V U hu k
  have hhigh := hitting_count V (insert 0 U) hin k
  rw [hv, huc] at hlow
  rw [hv, card_insert_of_notMem h0u, huc, ← Nat.sub_sub] at hhigh
  change _ ≤ ((V.powersetCard k).filter (Dominates n)).card ∧
    ((V.powersetCard k).filter (Dominates n)).card ≤ _
  constructor
  · rw [← hlow]
    apply card_le_card
    intro S hS
    obtain ⟨hSk, hit⟩ := mem_filter.mp hS
    obtain ⟨b, hbS, hbU⟩ := not_disjoint_iff.mp hit
    exact mem_filter.mpr ⟨hSk, fun a _ _ => ⟨b, hbS,
      Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right a b) (mem_filter.mp hbU).2⟩⟩
  · rw [← hhigh]
    apply card_le_card
    intro S hS
    obtain ⟨hSk, hDom⟩ := mem_filter.mp hS
    apply mem_filter.mpr
    refine ⟨hSk, not_disjoint_iff.mpr ?_⟩
    by_cases hzero : 0 ∈ S
    · exact ⟨0, hzero, mem_insert_self _ _⟩
    · obtain ⟨b, hbS, hcop⟩ := hDom 0 h0v hzero
      exact ⟨b, hbS, mem_insert_of_mem (mem_filter.mpr
        ⟨(mem_powersetCard.mp hSk).1 hbS, by simpa using hcop⟩)⟩

/-- Answer to Question 1, in the strict form at every internal index. -/
theorem strict_log_concave (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    d n (k-1) * d n (k+1) < (d n k)^2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := all_separated n j hn (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul (bounds n j hn).2 (bounds n (j+2) hn).2)
    (lt_of_lt_of_le h (Nat.pow_le_pow_left (bounds n (j+1) hn).1 2))

/-- Existence of a mode, with monotonicity on each side, on all indices 0,...,n. -/
theorem unimodal (n : ℕ) (hn : 2 ≤ n) :
    ∃ m ≤ n, (∀ k < m, d n k ≤ d n (k+1)) ∧
      (∀ k, m ≤ k → k < n → d n (k+1) ≤ d n k) := by
  classical
  let P (k : ℕ) := k = n ∨ d n (k+1) < d n k
  have hex : ∃ k, P k := ⟨n, Or.inl rfl⟩
  let m := Nat.find hex
  have hmn : m ≤ n := Nat.find_min' hex (Or.inl rfl)
  refine ⟨m, hmn, ?_, ?_⟩
  · intro k hkm
    exact le_of_not_gt (fun h => Nat.find_min hex hkm (Or.inr h))
  · intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
      intro hlt
      rcases (show P m from Nat.find_spec hex) with h | h
      · omega
      · exact h.le
    | succ k _ ih =>
      intro hlt
      have hstep := ih (by omega)
      have hLC := strict_log_concave n (k+1) hn (by omega) hlt
      by_contra! h
      have hprod := Nat.mul_le_mul hstep h.le
      simp only [Nat.add_sub_cancel, pow_two] at hLC
      omega

end Comaximal

#print axioms Comaximal.strict_log_concave
#print axioms Comaximal.unimodal
