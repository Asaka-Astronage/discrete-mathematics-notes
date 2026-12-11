module
public import ToroidalQueens.PlanarCompletion

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n] {α : Type*}

abbrev Plane (n : ℕ) := Board 2 n

def transverse (u : α → Plane n) (t : α → ZMod n) (v : Plane n) (q : α) :=
  u q-t q • v

noncomputable def holesOf (S : Finset α) (f : α → Plane n) := (S.image f)ᶜ

def companion (j : Fin 4) (x : Plane n) := if j=0 then x 1 else x 0

def linePoint (j : Fin 4) (c s : ZMod n) : Plane n :=
  ![![c,s],![s,c],![s,c-s],![s,s-c]] j

omit [NeZero n] in
theorem label_point (j : Fin 4) (c s : ZMod n) : label j (linePoint j c s)=c := by
  fin_cases j <;> simp [label,linePoint]

omit [NeZero n] in
theorem companion_point (j : Fin 4) (c s : ZMod n) : companion j (linePoint j c s)=s := by
  fin_cases j <;> simp [companion,linePoint]

omit [NeZero n] in
theorem point_recover (j : Fin 4) (x : Plane n) : linePoint j (label j x) (companion j x)=x := by
  funext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> fin_cases j <;> simp [linePoint,label,companion]

omit [NeZero n] in
theorem label_project (u : α → Plane n) (t : α → ZMod n) (v : Plane n) (q j) :
    label j (transverse u t v q)=label j (u q)-t q*label j v := by
  fin_cases j <;> simp [transverse,label] <;> ring

omit [NeZero n] in
theorem companion_project (u : α → Plane n) (t : α → ZMod n) (v : Plane n) (q j) :
    companion j (transverse u t v q)=companion j (u q)-t q*companion j v := by
  unfold companion
  split <;> rfl

noncomputable def inPlane (S : Finset α) (u : α → Plane n) (t : α → ZMod n)
    (v : Plane n) (j : Fin 4) (c : ZMod n) := S.filter fun q => label j (transverse u t v q)=c

noncomputable def onLine (B : Finset (Plane n)) (j : Fin 4) (c : ZMod n) :=
  B.filter fun x => label j x=c

omit [NeZero n] in
theorem inPlane_eq {S : Finset α} {u : α → Plane n} {t : α → ZMod n} {v w : Plane n}
    {j : Fin 4} (e : label j v=label j w) (c) : inPlane S u t v j c=inPlane S u t w j c := by
  ext q
  simp [inPlane,label_project,e]

omit [NeZero n] in
theorem time_injOn {S : Finset α} {u : α → Plane n} {t : α → ZMod n}
    (horizontal : ∀ j, Set.InjOn (fun q => (t q,label j (u q))) ↑S)
    (v j c) : Set.InjOn t ↑(inPlane S u t v j c) := by
  intro x hx y hy e
  obtain ⟨xs,ex⟩ := mem_filter.mp hx
  obtain ⟨ys,ey⟩ := mem_filter.mp hy
  apply horizontal j xs ys
  apply Prod.ext e
  change label j (u x)=label j (u y)
  change label j (transverse u t v x)=c at ex
  change label j (transverse u t v y)=c at ey
  rw [label_project,e] at ex
  rw [label_project] at ey
  exact sub_left_inj.mp (ex.trans ey.symm)

theorem plane_count {S : Finset α} {u : α → Plane n} {t : α → ZMod n} {v : Plane n}
    (proj : Set.InjOn (transverse u t v) ↑S) (j : Fin 4) (c : ZMod n) :
    (onLine (holesOf S (transverse u t v)) j c).card+(inPlane S u t v j c).card=n := by
  classical
  let f := transverse u t v
  let L := Finset.univ.image (linePoint j c)
  have line_mem (q : Plane n) : q∈L ↔ label j q=c := by
    constructor
    · rintro h
      obtain ⟨s,_,rfl⟩ := mem_image.mp h
      exact label_point .. 
    · intro h
      exact mem_image.mpr ⟨_,mem_univ _,h ▸ point_recover j q⟩
  let P := inPlane S u t v j c
  have incl : P.image f ⊆ L := by
    rintro q h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (line_mem _).mpr (mem_filter.mp hx).2
  have eq : onLine (holesOf S f) j c=L \ P.image f := by
    ext q
    simp only [onLine,mem_filter,holesOf,mem_compl,mem_sdiff,line_mem,mem_image,P,inPlane]
    change (¬ ∃ a∈S, f a=q) ∧ label j q=c ↔ label j q=c ∧ ¬∃ a, (a∈S ∧ label j (f a)=c) ∧ f a=q
    grind
  have sz : L.card=n := by
    have inj : Function.Injective (linePoint (n := n) j c) := by
      intro x y h
      simpa [companion_point] using congrArg (companion j) h
    simp [L,Finset.card_image_of_injective _ inj,ZMod.card]
  have e := Finset.card_le_card incl
  have eqc : (P.image f).card=P.card := card_image_iff.mpr (proj.mono (filter_subset ..))
  change (onLine (holesOf S f) j c).card+P.card=n
  rw [eq,card_sdiff_of_subset incl,eqc]
  omega

end ToroidalQueens
