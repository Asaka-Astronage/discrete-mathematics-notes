module
public import ToroidalQueens.Basic

@[expose] public section
namespace ToroidalQueens
open Finset
variable {d p : ℕ} [Fact p.Prime]

def Collinear (A : Finset (Board d p)) : Prop :=
  ∃ c v : Board d p, ∀ a ∈ A, ∃ t : ZMod p, a=c+t • v

/-- An affine scalar map preserves a finite set only if it fixes the centroid.
If there are as many such maps as points, a noncentral orbit fills the set. -/
theorem homothety_bound {A Y : Finset (Board d p)} (q : Board d p) (z : Board d p → ZMod p)
    (size : (A.card : ZMod p) ≠ 0) (nonlinear : ¬Collinear A)
    (nz : ∀ y ∈ Y, z y ≠ 0)
    (pres : ∀ y ∈ Y, A.image (fun a => y+z y • (a-q)) = A) : Y.card < A.card := by
  classical
  let m : ZMod p := A.card
  let c : Board d p := fun i => (∑ a ∈ A, a i)/m
  have center (y) (hy : y∈Y) (i) : y i=c i+z y*(q i-c i) := by
    let f (a : Board d p) := y+z y • (a-q)
    have inj : Function.Injective f := by
      intro a b e
      funext j
      have h := congrFun e j
      change y j+z y*(a j-q j)=y j+z y*(b j-q j) at h
      exact sub_left_inj.mp (mul_left_cancel₀ (nz y hy) (add_left_cancel h))
    have e := Finset.sum_image (f := fun a : Board d p => a i) (s := A) inj.injOn
    change (∑ a ∈ A.image (fun a => y+z y • (a-q)), a i) =
      ∑ a ∈ A, (y i+z y*(a i-q i)) at e
    rw [pres y hy,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib] at e
    simp only [sum_const,nsmul_eq_mul] at e
    dsimp [c,m]
    field_simp [size]
    linear_combination -e
  have zn : Set.InjOn z ↑Y := by
    intro y hy w hw e
    exact funext fun i => by rw [center y hy,center w hw,e]
  obtain ⟨a,ha,ac⟩ : ∃ a∈A, a≠c := by
    by_contra! h
    exact nonlinear ⟨c,0,fun b hb => ⟨0,by simp [h b hb]⟩⟩
  obtain ⟨j,hj⟩ : ∃ j,a j≠c j := by simpa [funext_iff] using ac
  let f (y : Board d p) := c+z y • (a-c)
  have mem (y) (hy : y ∈ Y) : f y ∈ A := by
    rw [←pres y hy]
    refine mem_image.mpr ⟨a,ha,funext fun i => ?_⟩
    change y i+z y*(a i-q i) = c i+z y*(a i-c i)
    rw [center y hy]; ring
  have fi : Set.InjOn f ↑Y := by
    intro y hy w hw e
    have t := congrFun e j
    exact zn hy hw (mul_right_cancel₀ (sub_ne_zero.mpr hj) (add_left_cancel t))
  by_contra! le
  have eq := Finset.eq_of_subset_of_card_le
    (show Y.image f ⊆ A from Finset.image_subset_iff.mpr mem)
    (show A.card ≤ (Y.image f).card by rw [Finset.card_image_iff.mpr fi]; exact le)
  apply nonlinear
  refine ⟨c,a-c,fun b hb => ?_⟩
  obtain ⟨y,_,rfl⟩ := mem_image.mp (eq.symm ▸ hb : b ∈ Y.image f)
  exact ⟨z y,rfl⟩

end ToroidalQueens
