module
public import ToroidalQueens.Pencil

@[expose] public section
namespace ToroidalQueens
variable {k n : ℕ} [NeZero n]

def view (i : Fin (k+1)) (a : ZMod n) (v : Board k n) (q : Board (k+1) n) : Board k n :=
  fun j => q (i.succAbove j)+(a-q i)*v j

omit [NeZero n] in
theorem signed_step {v : Board k n} (hv : Signed v) (t : ZMod n) (j) :
    t*v j = 0 ∨ t*v j = t ∨ t*v j = -t := by
  rcases hv j with e|e|e <;> simp [e]

omit [NeZero n] in
theorem view_injective_on {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S)
    (i a) {v : Board k n} (hv : Signed v) : Set.InjOn (view i a v) ↑S := by
  intro p hp q hq e
  apply hi hp hq
  refine ⟨p i-q i,(Fin.forall_iff_succAbove i).mpr ⟨Or.inr (Or.inl (by ring)),?_⟩⟩
  intro j
  have eq := congrFun e j
  change p (i.succAbove j)+(a-p i)*v j=q (i.succAbove j)+(a-q i)*v j at eq
  rcases hv j with h|h|h
  · left; simpa [h] using eq
  · right; left; rw [h,mul_one,mul_one] at eq; linear_combination eq
  · right; right; rw [h] at eq; linear_combination eq

/-- Each horizontal test line at an internally addable point contains a missing transverse label. -/
theorem line_meets_holes {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S)
    (i : Fin (k+1)) (a) {p : Board k n}
    (empty : ∀ q ∈ slice S i a, ¬Aligned q p)
    (v w : Board k n) (hw : Signed w) (unit : ∃ j, w j=1) :
    ∃ t : ZMod n, (fun j => p j+t*w j) ∉ S.image (view i a v) := by
  classical
  by_contra! no
  choose q hq eq using fun t => Finset.mem_image.mp (no t)
  have formula (t : ZMod n) (j) : q t (i.succAbove j) = p j+t*w j-(a-q t i)*v j := by
    have e := congrFun (eq t) j
    change q t (i.succAbove j)+(a-q t i)*v j = p j+t*w j at e
    linear_combination e
  have inj : Function.Injective (fun t => q t i) := by
    intro s t e
    change q s i = q t i at e
    have same : q s = q t := by
      apply hi (hq s) (hq t)
      refine ⟨s-t,(Fin.forall_iff_succAbove i).mpr ⟨Or.inl e,?_⟩⟩
      intro j
      rw [formula,formula,e]
      rcases hw j with h|h|h
      · left; simp [h]
      · right; left; rw [h]; ring
      · right; right; rw [h]; ring
    obtain ⟨j,hj⟩ := unit
    have e' := congrFun ((eq s).symm.trans ((congrArg (view i a v) same).trans (eq t))) j
    simpa [hj] using e'
  obtain ⟨s,hs⟩ := Finite.surjective_of_injective inj a
  change q s i=a at hs
  apply empty (drop i (q s)) (mem_slice.mpr (by rw [←hs,plug_drop]; exact hq s))
  refine ⟨s, fun j => ?_⟩
  simp only [drop]
  rw [formula,hs,sub_self,zero_mul,sub_zero]
  rcases hw j with h|h|h <;> simp [h,sub_eq_add_neg]

theorem transverse_label_missing (hn : Odd n) {S : Finset (Board (k+3) n)} (hi : IsQueenIndep S)
    (i : Fin (k+3)) (a) {p : Board (k+2) n}
    (empty : ∀ q ∈ slice S i a, ¬Aligned q p)
    {h} (hc : S.card+h=n^(k+2)) (small : h < 2^(k+2))
    (v : Board (k+2) n) (hv : Signed v) : p ∉ S.image (view i a v) := by
  classical
  intro hit
  let missing := (S.image (view i a v))ᶜ
  have count : missing.card = h := by
    simp only [missing,Finset.card_compl,Finset.card_image_iff.mpr (view_injective_on hi i a hv)]
    simp [Board,ZMod.card]; omega
  choose t ht using fun j : RayIndex k => line_meets_holes hi i a empty v (ray j)
    (ray_signed j) (ray_has_one j)
  let f (j : RayIndex k) : Board (k+2) n := fun l => p l+t j*ray j l
  have fmem (j) : f j ∈ missing := Finset.mem_compl.mpr (ht j)
  have inj : Function.Injective f := by
    intro j l e
    have ne : t j ≠ 0 := by intro z; apply ht j; simpa [z] using hit
    apply ray_separation hn ne
    intro u
    exact add_left_cancel (congrFun e u : p u+_ = p u+_)
  have lb := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun j _ => fmem j) inj.injOn
  simp [RayIndex,count,pow_succ] at lb small
  omega

end ToroidalQueens
