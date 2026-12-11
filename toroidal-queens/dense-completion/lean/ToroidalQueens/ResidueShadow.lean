module
public import ToroidalQueens.ResiduePlanes

@[expose] public section
namespace ToroidalQueens
open Finset
set_option maxHeartbeats 1000000
variable {α β : Type*}

noncomputable def pop [DecidableEq β] (S : Finset α) (f : α → β) (b : β) : ℤ :=
  (S.filter fun x => f x=b).card

private theorem sum_pop [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β) :
    ∑ b,pop S f b=S.card := by
  unfold pop
  exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f) (fun _ _ => mem_univ _)).symm

private theorem collision_sum [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β) :
    ∑ b,(pop S f b)^2 = ∑ x∈S,∑ y∈S,if f x=f y then (1:ℤ) else 0 := by
  classical
  calc
    _ = ∑ b,∑ x∈S with f x=b, pop S f (f x) := by
      apply sum_congr rfl
      intro b _
      rw [sum_congr rfl (g := fun _ => pop S f b) (fun x hx => congrArg (pop S f) (mem_filter.mp hx).2)]
      simp [pop,pow_two]
    _ = ∑ x∈S,pop S f (f x) := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp [pop,eq_comm]

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

omit [NeZero n] in
private theorem equal_freq (x y : Cube p) :
    (∑ a : Cube p,if residueDot a x=residueDot a y then (1:ℤ) else 0) =
      (p:ℤ)^2 + (if x=y then (p:ℤ)^3-(p:ℤ)^2 else 0) := by
  classical
  by_cases eq : x=y
  · simp [eq,Cube,Board,ZMod.card]
  · have ne : x-y≠0 := sub_ne_zero.mpr eq
    have e (a : Cube p) : residueDot a x=residueDot a y ↔ residueDot a (x-y)=0 := by
      simp [residueDot,mul_sub,sum_sub_distrib,sub_eq_zero]
    simp only [ite_eq_right eq,add_zero,e,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast residue_kernel_count ne

omit [NeZero n] in
private theorem finite_parseval (S : Finset α) (low : α → Cube p) :
    ∑ a : Cube p, ∑ b : ZMod p,(pop S (fun x => residueDot a (low x)) b)^2 =
      (p:ℤ)^2*(S.card:ℤ)^2+((p:ℤ)^3-p^2)*(∑ x,(pop S low x)^2) := by
  classical
  simp_rw [collision_sum]
  rw [sum_comm]
  calc
    _ = ∑ x∈S,∑ y∈S, ((p:ℤ)^2 + (if low x=low y then (p:ℤ)^3-p^2 else 0)) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]; exact sum_congr rfl (fun y _ => equal_freq _ _)
    _ = _ := by
      simp_rw [mul_sum,sum_add_distrib,mul_ite,mul_one,mul_zero]
      simp [pow_two,mul_assoc,mul_left_comm]
      left; ring

omit [NeZero n] in
private theorem freq_zero (S : Finset α) (low : α → Cube p) :
    ∑ b : ZMod p, (pop S (fun x => residueDot 0 (low x)) b)^2 = (S.card:ℤ)^2 := by
  rw [collision_sum]
  simp [residueDot,pow_two]

/-- Unnormalized Parseval in collision-count form. Each nonzero frequency
hyperplane has a signed direction in its kernel when p < 8. -/
theorem shadow_variance {m h : ℕ} (nm : n=p*m) (hp : p<8) {S : Finset (Cube n)}
    (hi : IsQueenIndep S) (hc : S.card+h=n^2) (d : p∣n) :
    (p:ℤ)^3*(∑ x,(pop S (reduceCube d) x)^2)-(S.card:ℤ)^2 ≤ ((p:ℤ)^3-1)*h^2 := by
  classical
  let low := reduceCube d
  let L : ℤ := S.card
  let C : ℤ := p*(m:ℤ)^2
  let W (a : Cube p) := pop S (fun x => residueDot a (low x))
  let E (a : Cube p) := (p:ℤ)*∑ b,(W a b)^2-L^2
  have mass : (p:ℤ)*C=L+h := by
    have e : (S.card:ℤ)+h=(n:ℤ)^2 := by exact_mod_cast hc
    conv_rhs at e => rw [nm,Nat.cast_mul]
    dsimp [C,L]; linear_combination -e
  have ub (a : Cube p) (ne : a≠0) : E a ≤ (p-1:ℤ)*h^2 := by
    let D := fun b => C-W a b
    have pos (b) : 0 ≤ D b := by
      apply sub_nonneg.mpr
      dsimp only [W,C,pop,low]
      exact_mod_cast residue_plane_capacity nm hp hi ne b d
    have sum : ∑ b,D b=(h:ℤ) := by
      simp only [D,W,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_pop]
      change _-L=_; omega
    have bound (b) : D b ≤ h := sum ▸ single_le_sum (s := univ) (fun x _ => pos x) (mem_univ b)
    have sq : ∑ b,(D b)^2 ≤ (h:ℤ)^2 := by
      calc
        _ ≤ ∑ b,D b*(h:ℤ) := sum_le_sum fun b _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (bound b) (pos b)
        _ = _ := by rw [←sum_mul,sum,pow_two]
    have split : ∑ b,(W a b)^2=(p:ℤ)*C^2-2*C*h+∑ b,(D b)^2 := by
      calc
        _ = ∑ b,(C^2-(2*C)*D b+(D b)^2) := sum_congr rfl fun b _ => by dsimp [D]; ring
        _ = _ := by simp [sum_add_distrib,sum_sub_distrib,←mul_sum,sum,ZMod.card]
    change (p:ℤ)*(∑ b,(W a b)^2)-L^2 ≤ _
    rw [split]
    have eq : L=(p:ℤ)*C-h := by omega
    rw [eq]
    nlinarith [mul_nonneg (show (0:ℤ)≤p by positivity) (sub_nonneg.mpr sq)]
  have bnd := sum_le_sum (s := (univ : Finset (Cube p)).erase 0) (fun a ha => ub a (mem_erase.mp ha).1)
  have total := sum_erase_add univ E (mem_univ (0:Cube p))
  have all : ∑ a,E a=(p:ℤ)*(((p:ℤ)^2*L^2)+((p:ℤ)^3-p^2)*(∑ x,(pop S low x)^2))-(p:ℤ)^3*L^2 := by
    simp only [E,sum_sub_distrib,←mul_sum,W,finite_parseval,sum_const,card_univ,nsmul_eq_mul]
    simp [Cube,Board,ZMod.card,L]
  have zero : E 0=((p:ℤ)-1)*L^2 := by dsimp only [E,W]; rw [freq_zero]; dsimp [L]; ring
  rw [all,zero] at total
  have cp : ((univ : Finset (Cube p)).erase 0).card=p^3-1 := by simp [Cube,Board,ZMod.card]
  have pp : 1<p := (Fact.out : p.Prime).one_lt
  have pp' : (1:ℤ)<p := by exact_mod_cast pp
  simp only [sum_const,cp,nsmul_eq_mul,Nat.cast_sub (Nat.one_le_pow 3 p (by omega)),Nat.cast_pow,Nat.cast_one] at bnd
  change (p:ℤ)^3*(∑ x,(pop S low x)^2)-L^2 ≤ _
  apply le_of_mul_le_mul_left (a := (p:ℤ)-1) _ (by omega : 0<(p:ℤ)-1)
  ring_nf at total bnd ⊢
  linarith only [total,bnd]

theorem residue_shadow_bound {m h : ℕ} (nm : n=p*m) (hp : p<8)
    {S : Finset (Cube n)} (hi : IsQueenIndep S) (hc : S.card+h=n^2) :
    let r : ℤ := (m^2%p:ℕ)
    (p:ℤ)*h^2+(p-2*r)*h ≥ (p:ℤ)^2*r*(p-r) := by
  classical
  let d : p∣n := ⟨m,nm⟩
  let F := pop S (reduceCube d)
  let k : ℤ := (m^2/p:ℕ)
  let r : ℤ := (m^2%p:ℕ)
  have div : (m:ℤ)^2=p*k+r := by dsimp only [k,r]; exact_mod_cast (Nat.div_add_mod (m^2) p).symm
  have size : (S.card:ℤ)=(p:ℤ)^2*((p:ℤ)*k+r)-h := by
    have e : (S.card:ℤ)+h=(n:ℤ)^2 := by exact_mod_cast hc
    conv_rhs at e => rw [nm,Nat.cast_mul]
    linear_combination e+(p:ℤ)^2*div
  have pt (x : Cube p) : 0 ≤ (F x-k)*(F x-k-1) := by
    by_cases small : F x ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have bnd := sum_nonneg (s := univ) (fun x _ => pt x)
  have exp (x) : (F x-k)*(F x-k-1)=(F x)^2-(2*k+1)*F x+(k^2+k) := by ring
  simp only [exp,sum_add_distrib,sum_sub_distrib,←mul_sum,F,sum_pop,sum_const,card_univ,nsmul_eq_mul] at bnd
  simp only [Cube,Board,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card,Nat.cast_pow,size] at bnd
  have high := shadow_variance nm hp hi hc d
  rw [size] at high
  have e := le_trans (mul_le_mul_of_nonneg_left bnd (show 0 ≤ (p:ℤ)^3 by positivity))
    (show _ ≤ _ from le_refl _)
  change (p:ℤ)^2*r*(p-r) ≤ (p:ℤ)*h^2+(p-2*r)*h
  apply le_of_mul_le_mul_left (a := (p:ℤ)^2) _ (by have := (Fact.out : p.Prime).pos; positivity)
  ring_nf at high e ⊢
  linarith only [high,e]

private theorem square_residue {p m : ℕ} [Fact p.Prime] (ne : ¬p∣m) : 0 < m^2%p := by
  by_contra! h
  have dvd := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
  exact ne ((Fact.out : Nat.Prime p).dvd_of_dvd_pow dvd)

theorem five_exactly_divides {S : Finset (Cube n)} (hn : 5∣n) (hn' : ¬25∣n)
    (hi : IsQueenIndep S) {h} (hc : S.card+h=n^2) : 5 ≤ h := by
  obtain ⟨m,eq⟩ := hn
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ne : ¬5∣m := by rintro ⟨k,hk⟩; exact hn' ⟨k,by rw [eq,hk]; ring⟩
  have b := residue_shadow_bound eq (by decide) hi hc
  have lo := square_residue ne
  have hi' := Nat.mod_lt (m^2) (by decide : 0<5)
  generalize m^2%5=r at b lo hi'
  by_contra! small
  interval_cases h <;> interval_cases r <;> norm_num at b

theorem seven_exactly_divides {S : Finset (Cube n)} (hn : 7∣n) (hn' : ¬49∣n)
    (hi : IsQueenIndep S) {h} (hc : S.card+h=n^2) : 7 ≤ h := by
  obtain ⟨m,eq⟩ := hn
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ne : ¬7∣m := by rintro ⟨k,hk⟩; exact hn' ⟨k,by rw [eq,hk]; ring⟩
  have b := residue_shadow_bound eq (by decide) hi hc
  have lo := square_residue ne
  have hi' := Nat.mod_lt (m^2) (by decide : 0<7)
  generalize m^2%7=r at b lo hi'
  by_contra! small
  interval_cases h <;> interval_cases r <;> norm_num at b

theorem side_thirtyfive {S : Finset (Cube 35)} (hi : IsQueenIndep S) : S.card ≤ 1215 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have cap : S.card ≤ 35^2 := card_le_capacity hi
  let h := 35^2-S.card
  have eq : S.card+h=35^2 := by dsimp [h]; omega
  have b := residue_shadow_bound (p := 7) (m := 5) (by decide : 35=7*5) (by decide) hi eq
  by_contra! large
  have small : h ≤ 9 := by omega
  interval_cases h <;> norm_num at b

end ToroidalQueens
