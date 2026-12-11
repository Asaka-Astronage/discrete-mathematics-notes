module
public import ToroidalQueens.Pencil

@[expose] public section
namespace ToroidalQueens
open Finset
variable {d p : ℕ}

def M (d : ℕ) := (3^d-1)/2

theorem twice_M (d : ℕ) : 2*M d+1=3^d := by
  have h : Odd (3^d) := (by decide : Odd 3).pow
  obtain ⟨k,hk⟩ := h
  unfold M
  omega

theorem binary_bound (d : ℕ) : 2^d ≤ M d+1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    have := twice_M d
    have h := twice_M (d+1)
    rw [pow_succ] at h ⊢
    have := Nat.pow_le_pow_left (by decide : 2≤3) d
    omega

def height {R : Type*} [CommRing R] (x : Fin d → R) : R :=
  ∑ i, 2^i.val*x i

theorem height_add {R : Type*} [CommRing R] (x y : Fin d → R) :
    height (x+y) = height x + height y := by simp [height,mul_add,sum_add_distrib]

theorem height_smul {R : Type*} [CommRing R] (a : R) (x : Fin d → R) :
    height (a • x) = a*height x := by
  unfold height
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_left_comm]

theorem height_sub {R : Type*} [CommRing R] (x y : Fin d → R) :
    height (x-y) = height x-height y := by simp [height,mul_sub,sum_sub_distrib]

private theorem digit_bound (v : Fin d → ℤ) (hv : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) :
    -(2^d) < height v ∧ height v < 2^d ∧ (height v = 0 → v=0) := by
  induction d with
  | zero => simp [height,Subsingleton.elim v 0]
  | succ d ih =>
    let w : Fin d → ℤ := fun i => v i.castSucc
    obtain ⟨lo,hi,inj⟩ := ih w (fun i => hv i.castSucc)
    have e : height v = height w + 2^d*v (Fin.last d) := by
      simp [height,Fin.sum_univ_castSucc,w]
    rw [e,pow_succ]
    rcases hv (Fin.last d) with z|one|neg
    · simp only [z,mul_zero,add_zero]
      refine ⟨by linarith,by linarith,fun h => ?_⟩
      have eq := inj h
      funext i
      refine Fin.lastCases z (fun j => congrFun eq j) i
    · simp only [one,mul_one]; exact ⟨by linarith,by linarith,by intro h; linarith⟩
    · simp only [neg,mul_neg,mul_one]; exact ⟨by linarith,by linarith,by intro h; linarith⟩

theorem height_ne_zero (hp : M d < p) {v : Board d p} (hv : IsQueenDirection v) :
    height v ≠ 0 := by
  classical
  let w : Fin d → ℤ := fun i => if v i = 0 then 0 else if v i = 1 then 1 else -1
  have digits (i) : w i=0 ∨ w i=1 ∨ w i= -1 := by dsimp [w]; split_ifs <;> simp
  have cast (i) : (w i : ZMod p)=v i := by
    dsimp [w]
    split_ifs with e f
    · simpa using e.symm
    · simpa using f.symm
    · simpa using ((hv.2 i).resolve_left e |>.resolve_left f).symm
  have val : ((height w : ℤ) : ZMod p) = height v := by simp [height,cast]
  intro h
  have dvd := (CharP.intCast_eq_zero_iff (ZMod p) p (height w)).mp (val.trans h)
  obtain ⟨a,ha⟩ := dvd
  have ⟨lo,hi,inj⟩ := digit_bound w digits
  have b : (2:ℤ)^d ≤ p := by exact_mod_cast (show 2^d≤p by have := binary_bound d; omega)
  have zero : height w = 0 := by
    rcases lt_trichotomy a 0 with neg|z|pos
    · have le : a ≤ -1 := by omega
      nlinarith [mul_nonneg (show (0:ℤ)≤p by positivity) (show 0 ≤ -1-a by omega)]
    · simp [ha,z]
    · nlinarith [mul_nonneg (show (0:ℤ)≤p by positivity) (show 0 ≤ a-1 by omega)]
  apply hv.1
  funext i
  rw [←cast,inj zero]
  simp

noncomputable def directions (d p : ℕ) : Finset (Board d p) :=
  (Fintype.piFinset fun _ => ({0,1,-1} : Finset (ZMod p))).erase 0

@[simp] theorem mem_directions {v : Board d p} : v ∈ directions d p ↔ IsQueenDirection v := by
  simp [directions,IsQueenDirection,Fintype.mem_piFinset]

theorem directions_card [Fact (2<p)] : (directions d p).card=3^d-1 := by
  have nz : (0:ZMod p) ≠ 1 := by have : Fact (1<p) := ⟨by have := Fact.out (p := 2<p); omega⟩; exact zero_ne_one
  have ng : (-1:ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have neg : (0:ZMod p) ≠ -1 := by simpa using nz.symm
  have card : ({0,1,-1} : Finset (ZMod p)).card=3 := by simp [nz,ng.symm,neg]
  have h : (0 : Board d p) ∈ Fintype.piFinset (fun _ => ({0,1,-1} : Finset (ZMod p))) := by simp
  simp [directions,Finset.card_erase_of_mem h,Fintype.card_piFinset,card]

end ToroidalQueens
