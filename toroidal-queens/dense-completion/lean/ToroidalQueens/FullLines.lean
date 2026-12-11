module
public import ToroidalQueens.Propagation

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n k : ℕ} [NeZero n]

theorem full_line_hits {T : Finset (Board (k+1) n)} (full : IsFull T) (P v : Board (k+1) n)
    (hv : Signed v) (one : ∃ i,v i=1) : ∃ t : ZMod n,P + t • v ∈ T := by
  classical
  obtain ⟨i,hi⟩ := one
  let f := view i (P i) (drop i v)
  have inj := view_injective_on full.1 i (P i) (show Signed (drop i v) from fun j => hv _)
  have all : T.image f=univ := Finset.eq_univ_of_card _ (by
    rw [card_image_iff.mpr inj,full.2]; simp [Board,ZMod.card])
  obtain ⟨q,qt,eq⟩ := mem_image.mp (show drop i P ∈ T.image f by simp [all])
  refine ⟨q i-P i,?_⟩
  have he : P+(q i-P i) • v=q := by
    funext j
    refine (Fin.forall_iff_succAbove i (P := fun j => (P+(q i-P i) • v) j=q j)).mpr ⟨?_,?_⟩ j
    · change P i+(q i-P i)*v i=q i; rw [hi]; ring
    · intro l
      have e := congrFun eq l
      change q (i.succAbove l)+(P i-q i)*v (i.succAbove l)=P (i.succAbove l) at e
      change P (i.succAbove l)+(q i-P i)*v (i.succAbove l)=q (i.succAbove l)
      linear_combination -e
  rwa [he]

theorem full_contains_addable (hn : Odd n) {S T : Finset (Board (k+2) n)} (sub : S⊆T)
    (full : IsFull T) {P} (empty : ∀ q∈S,¬Aligned q P) (small : T.card-S.card < 2^(k+2)) : P∈T := by
  classical
  by_contra outside
  choose t ht using fun j : RayIndex k => full_line_hits full P (ray j) (ray_signed j) (ray_has_one j)
  let f (j : RayIndex k) := P+t j • ray j
  have nz (j) : t j≠0 := by intro z; exact outside (by simpa [z] using ht j)
  have fi : Function.Injective f := by
    intro j l e
    apply ray_separation hn (nz j)
    intro i
    exact add_left_cancel (congrFun e i : P i+_=P i+_)
  have mem (j) : f j∈T \ S := by
    refine mem_sdiff.mpr ⟨ht j,fun h => empty _ h ⟨t j,fun i => ?_⟩⟩
    change P i+t j*ray j i=P i ∨ P i+t j*ray j i=P i+t j ∨ P i+t j*ray j i=P i-t j
    rcases ray_signed (n := n) j i with e|e|e <;> simp [e,sub_eq_add_neg]
  have le := card_le_card_of_injOn (s := univ) f (fun j _ => mem j) fi.injOn
  simp [RayIndex,card_sdiff_of_subset sub] at le
  simp [pow_succ] at small
  omega

end ToroidalQueens
