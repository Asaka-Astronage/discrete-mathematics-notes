module
public import ToroidalQueens.PlanarCompletion
public import ToroidalQueens.Slices

@[expose] public section
namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

theorem sum_residue_power (e : ℕ) :
    ∑ x : ZMod n, x^e = ((∑ i ∈ Finset.range n, i^e : ℕ) : ZMod n) := by
  rw [Nat.cast_sum, ←Fin.sum_univ_eq_sum_range]
  rw [←Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun x => x^e)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow]
  congr 1
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv _ ) i)).symm

theorem full_plane_label_sum {S : Finset (Board 2 n)} (h : IsFull S) (j : Fin 4)
    (f : ZMod n → ZMod n) : ∑ p ∈ S, f (label j p) = ∑ x, f x := by
  classical
  have inj := indep_plane_iff.mp h.1 j
  rw [←Finset.sum_image inj]
  have e := h.2
  simp only [Nat.reduceSub,pow_one] at e
  rw [Finset.eq_univ_of_card (S.image (label j)) (by rw [Finset.card_image_iff.mpr inj,e,ZMod.card])]

theorem even_plane_not_full (hn : Even n) {S : Finset (Board 2 n)} : ¬IsFull S := by
  intro h
  have hx := full_plane_label_sum h 0 id
  have hy := full_plane_label_sum h 1 id
  have hd := full_plane_label_sum h 3 id
  change ∑ p ∈ S, (p 0 - p 1) = ∑ x : ZMod n, x at hd
  rw [Finset.sum_sub_distrib] at hd
  change ∑ p ∈ S, p 0 = ∑ x : ZMod n, x at hx
  change ∑ p ∈ S, p 1 = ∑ x : ZMod n, x at hy
  rw [hx,hy,sub_self] at hd
  have hz := sum_residue_power (n := n) 1
  simp only [pow_one,←hd] at hz
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz.symm
  have eq := Finset.sum_range_id_mul_two n
  rw [hk,Nat.mul_assoc] at eq
  have := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) eq
  obtain ⟨m,hm⟩ := hn
  have := NeZero.pos n
  omega

theorem even_deficit (hn : Even n) (k : ℕ) {S : Finset (Board (2+k) n)} (hi : IsQueenIndep S) :
    S.card + n^k ≤ n^(k+1) := by
  have bound (T : Finset (Board 2 n)) (h : IsQueenIndep T) : T.card ≤ n-1 := by
    have b : T.card ≤ n := by simpa using card_le_capacity h
    have ne : T.card ≠ n := fun e => even_plane_not_full hn ⟨h,by simpa using e⟩
    omega
  have b := lift_slice_bound bound k S hi
  have eq : (n-1)*n^k+n^k = n^(k+1) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (NeZero.pos n),pow_succ,Nat.mul_comm]
  omega

omit [NeZero n] in
theorem even_gap_ge_threshold (hn : 4 ≤ n) (k : ℕ) : 2^(k+2) ≤ n^(k+1) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    calc
      _ = 2^(k+2)*2 := pow_succ ..
      _ ≤ n^(k+1)*n := Nat.mul_le_mul ih (by omega)
      _ = _ := (pow_succ ..).symm

private theorem six_sum_squares (n : ℕ) :
    6*(∑ i ∈ Finset.range n, (i:ℤ)^2) = n*(n-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Nat.cast_succ]; linear_combination ih

theorem three_square_obstruction (hn : 3 ∣ n) : 2*(∑ x : ZMod n, x^2) ≠ 0 := by
  intro hz
  rw [sum_residue_power] at hz
  have hd : n ∣ 2*(∑ i ∈ Finset.range n, i^2) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
  obtain ⟨k,hk⟩ := hd
  have he := six_sum_squares n
  have hk' : (2:ℤ)*(∑ i ∈ Finset.range n, (i:ℤ)^2) = n*k := by exact_mod_cast hk
  have eq : (n:ℤ)*(3*k) = n*((n-1)*(2*n-1)) := by linear_combination he - 3*hk'
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e := mul_left_cancel₀ hn' eq
  obtain ⟨m,rfl⟩ := hn
  push_cast at e
  have e' : 3*((k:ℤ) - (6*m^2-3*m)) = 1 := by linear_combination e
  omega

theorem three_plane_not_full (hn : 3 ∣ n) {S : Finset (Board 2 n)} : ¬IsFull S := by
  intro h
  have get := full_plane_label_sum h
  let f := fun x : ZMod n => x^2
  have h₀ := get 0 f
  have h₁ := get 1 f
  have h₂ := get 2 f
  have h₃ := get 3 f
  have e : (∑ p ∈ S, (label 2 p)^2) + (∑ p ∈ S, (label 3 p)^2) =
      2*(∑ p ∈ S, (label 0 p)^2)+2*(∑ p ∈ S, (label 1 p)^2) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change (p 0+p 1)^2+(p 0-p 1)^2=2*(p 0)^2+2*(p 1)^2
    ring
  change (∑ p ∈ S, f (label 2 p)) + _ = 2*(∑ p ∈ S, f (label 0 p))+_ at e
  rw [h₂,h₃,h₀,h₁] at e
  exact three_square_obstruction hn (by dsimp [f] at e; linear_combination -e)

theorem three_divides_cube_gap (hn : 3 ∣ n) (ho : Odd n) {S : Finset (Board 3 n)}
    (hi : IsQueenIndep S) : S.card + 2*n ≤ n^2 := by
  have bound (T : Finset (Board 2 n)) (ht : IsQueenIndep T) : T.card ≤ n-2 := by
    have b : T.card ≤ n := by simpa using card_le_capacity ht
    have ne : T.card ≠ n := fun e => three_plane_not_full hn ⟨ht,by simpa using e⟩
    by_contra! small
    have hc : T.card+1=n := by omega
    obtain ⟨U,hu,_⟩ := odd_plane_one_hole ho ht hc
    exact three_plane_not_full hn hu.2
  have b := lift_slice_bound bound 1 S hi
  have p := NeZero.pos n
  have hn2 : 2 ≤ n := by omega
  have e : (n-2)*n+2*n=n^2 := by rw [←Nat.add_mul,Nat.sub_add_cancel hn2,pow_two]
  simp only [pow_one] at b
  omega

end ToroidalQueens
