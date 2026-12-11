module
public import ToroidalQueens.BlockPropagation
public import ToroidalQueens.OddCompletion

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n] {α : Type*}

def Proposed (S : Finset α) (u : α → Plane n) (t : α → ZMod n) (b : ZMod n) (p : Plane n) :=
  ∀ q ∈ S,t q=b → ∀ j,label j (u q)≠label j p

omit [NeZero n] in
theorem label_sub (j : Fin 4) (x y : Plane n) : label j (x-y)=label j x-label j y := by
  fin_cases j <;> simp [label] <;> ring

omit [NeZero n] in
theorem centered_horizontal {S : Finset α} {u : α → Plane n} {t : α → ZMod n}
    (hor : Horizontal S u t) (b p) : Horizontal S (fun x => u x-p) (fun x => t x-b) := by
  intro j x hx y hy e
  apply hor j hx hy
  apply Prod.ext
  · exact sub_left_inj.mp (congrArg Prod.fst e)
  · have h := congrArg Prod.snd e
    change label j (u x-p)=label j (u y-p) at h
    simpa only [label_sub,sub_left_inj] using h

omit [NeZero n] in
theorem centered_vacant {S : Finset α} {u : α → Plane n} {t : α → ZMod n} {b p}
    (prop : Proposed S u t b p) : Vacant S (fun x => u x-p) (fun x => t x-b) := by
  intro q hq h j
  exact fun e => prop q hq (sub_eq_zero.mp h) j (sub_eq_zero.mp ((label_sub ..).symm.trans e))

noncomputable def level (S : Finset α) (t : α → ZMod n) (a : ZMod n) := S.filter fun q => t q=a

theorem one_proposal {S : Finset α} {u : α → Plane n} {t : α → ZMod n} (hor : Horizontal S u t)
    (hn : Odd n) {a : ZMod n} (one : (level S t a).card+1=n) : ∃ p,Proposed S u t a p := by
  classical
  let L := level S t a
  have sep (j) : Set.InjOn (fun x => label j (u x)) ↑L := by
    intro x hx y hy e
    obtain ⟨xs,ex⟩ := mem_filter.mp hx
    obtain ⟨ys,ey⟩ := mem_filter.mp hy
    exact hor j xs ys (Prod.ext (ex.trans ey.symm) e)
  have inj : Set.InjOn u ↑L := fun _ hx _ hy e => sep 0 hx hy (congrArg (label 0) e)
  let I := L.image u
  have hi : IsQueenIndep I := by
    apply indep_plane_iff.mpr
    intro j x hx y hy e
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    exact congrArg u (sep j hr hs e)
  have card : I.card+1=n := by rwa [show I.card=L.card from card_image_iff.mpr inj]
  obtain ⟨U,⟨sub,full⟩,_⟩ := odd_plane_one_hole hn hi card
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (U \ I).card by
    rw [card_sdiff_of_subset sub]
    have e : U.card=n := by simpa using full.2
    omega)
  obtain ⟨pu,pi⟩ := mem_sdiff.mp hp
  refine ⟨p,fun q hq eq j he => ?_⟩
  have m : u q∈I := mem_image_of_mem _ (mem_filter.mpr ⟨hq,eq⟩)
  exact pi (indep_plane_iff.mp full.1 j (sub m) pu he ▸ m)

abbrev Cube (n : ℕ) := Board 3 n
def Covered (S : Finset (Cube n)) := ∀ p,∃ q∈S,Aligned q p

omit [NeZero n] in
theorem coord_horizontal {S : Finset (Cube n)} (hi : IsQueenIndep S) (i : Fin 3) :
    Horizontal S (drop i) (fun x => x i) := by
  intro j x hx y hy e
  have et : x i=y i := congrArg Prod.fst e
  have al := aligned_plane.mpr (show ∃ l,label l (drop i x)=label l (drop i y) from ⟨j,congrArg Prod.snd e⟩)
  obtain ⟨b,ht⟩ := al
  exact hi hx hy ⟨b,(Fin.forall_iff_succAbove i).mpr ⟨Or.inl et,ht⟩⟩

theorem coord_blocks {S : Finset (Cube n)} (hi : IsQueenIndep S) (cov : Covered S)
    (hc : S.card+4=n^2) (hn : Odd n) {i : Fin 3} {a p}
    (prop : Proposed S (drop i) (fun x => x i) a p) :
    ∀ v : Plane n, Signed v → p ∈ S.image (view i a v) ∧
      ∀ j,(S.filter fun q => label j (view i a v q)=label j p).card+1=n := by
  classical
  let u := fun q : Cube n => drop i q-p
  let t := fun q : Cube n => q i-a
  have hor : Horizontal S u t := centered_horizontal (coord_horizontal hi i) a p
  have vac : Vacant S u t := centered_vacant prop
  have eq (v : Plane n) (q : Cube n) : transverse u t v q=view i a v q-p := by
    funext j
    change q (i.succAbove j)-p j-(q i-a)*v j=q (i.succAbove j)+(a-q i)*v j-p j
    ring
  have inj (v : Plane n) (hv : Signed v) : Set.InjOn (transverse u t v) ↑S := by
    intro x hx y hy e
    apply view_injective_on hi i a hv hx hy
    simpa only [eq,sub_left_inj] using e
  have hit (v : Plane n) : (0:Plane n) ∈ S.image (transverse u t v) ↔ p∈S.image (view i a v) := by
    simp only [mem_image,eq,sub_eq_zero]
  have empty (r) (hr : r∈slice S i a) (al : Aligned r p) : False := by
    obtain ⟨j,e⟩ := aligned_plane.mp al
    apply prop _ (mem_slice.mp hr) (plug_at ..) j
    have dr : drop i (plug i a r)=r := funext fun j => plug_other ..
    rwa [dr]
  obtain ⟨v,hv,bv⟩ : ∃ v : Plane n,Signed v ∧ p∈S.image (view i a v) := by
    by_contra! m
    obtain ⟨q,hq,al⟩ := cov (plug i a p)
    exact addable_of_missing empty m _ hq al
  intro w hw
  let mid : Plane n := ![v 0,w 1]
  have sm : Signed mid := fun j => by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact hv 0
    · exact hw 1
  have bmid := propagate_block hn hc hor vac (inj v hv) (inj mid sm) (j := 0) rfl ((hit v).mpr bv)
  have bw := propagate_block hn hc hor vac (inj mid sm) (inj w hw) (j := 1) rfl bmid
  refine ⟨(hit w).mp bw,fun j => ?_⟩
  simpa only [inPlane,eq,label_sub,sub_eq_zero] using blocked_plane_single hn hc hor vac (inj w hw) bw j

end ToroidalQueens
