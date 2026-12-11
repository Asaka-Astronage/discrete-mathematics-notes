module
public import ToroidalQueens.SquareProjections
public import ToroidalQueens.PlaneCounts

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n] {α : Type*}
variable {S : Finset α} {u : α → Plane n} {t : α → ZMod n}

def Vacant (S : Finset α) (u : α → Plane n) (t : α → ZMod n) :=
  ∀ x∈S, t x=0 → ∀ j,label j (u x)≠0

def Horizontal (S : Finset α) (u : α → Plane n) (t : α → ZMod n) :=
  ∀ j, Set.InjOn (fun q => (t q,label j (u q))) ↑S

omit [NeZero n] in
theorem time_zero_missing (vac : Vacant S u t) (v j) : (0:ZMod n) ∉ (inPlane S u t v j 0).image t := by
  rintro he
  obtain ⟨q,hq,h⟩ := mem_image.mp he
  obtain ⟨qs,eq⟩ := mem_filter.mp hq
  apply vac q qs h j
  change label j (transverse u t v q)=0 at eq
  simpa [label_project,h] using eq

theorem blocked_plane_single (hn : Odd n) (hc : S.card+4=n^2) (hor : Horizontal S u t)
    (vac : Vacant S u t) {v : Plane n} (pv : Set.InjOn (transverse u t v) ↑S)
    (blocked : 0∈S.image (transverse u t v)) :
    ∀ j,(inPlane S u t v j 0).card+1=n := by
  classical
  let B := holesOf S (transverse u t v)
  have card : B.card=4 := by simp [B,holesOf,card_compl,card_image_iff.mpr pv,Board,Plane,ZMod.card]; omega
  have nonempty (j : Fin 4) : (onLine B j 0).Nonempty := by
    have inj := time_injOn hor v j 0
    have h := time_zero_missing vac v j
    have bound := card_le_card (show (inPlane S u t v j 0).image t ⊆ univ.erase 0 from
      fun x hx => mem_erase.mpr ⟨fun e => h (e ▸ hx),mem_univ _⟩)
    rw [card_image_iff.mpr inj] at bound
    simp [ZMod.card] at bound
    have sum := plane_count pv j 0
    apply card_pos.mp
    change 0 < (onLine (holesOf S (transverse u t v)) j 0).card
    have := NeZero.pos n
    omega
  choose w hw using nonempty
  have on (j) : label j (w j)=0 := (mem_filter.mp (hw j)).2
  have nz (j) : w j ≠ 0 := by intro e; exact (mem_compl.mp (mem_filter.mp (hw j)).1) (e ▸ blocked)
  have unique (i j : Fin 4) (e : label j (w i)=0) : i=j := by
    by_contra ne
    apply nz i
    apply two_labels_determine hn ne
    · exact (on i).trans (by fin_cases i <;> simp [label])
    · fin_cases j <;> simpa [label] using e
  have inj : Function.Injective w := fun i j e => unique i j (e ▸ on j)
  have eq : univ.image w=B := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun j _ => (mem_filter.mp (hw j)).1))
    (by rw [card_image_of_injective _ inj,card]; simp)
  intro j
  have single : onLine B j 0={w j} := by
    ext x
    constructor
    · intro hx
      obtain ⟨xb,ex⟩ := mem_filter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (eq.symm ▸ xb : x∈univ.image w)
      exact mem_singleton.mpr (congrArg w (unique i j ex))
    · simpa only [mem_singleton] using (fun e : x=w j => e ▸ hw j)
  have s := plane_count pv j 0
  change (onLine B j 0).card+_=n at s
  rw [single,card_singleton] at s
  omega

private theorem single_miss {U : Finset α} {f : α → ZMod n} (fi : Set.InjOn f ↑U)
    (hc : U.card+1=n) : ∃ a,(U.image f)ᶜ={a} ∧ a+∑ x ∈ U,f x=∑ z : ZMod n,z := by
  classical
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (U.image f)ᶜ.card=1 by rw [card_compl,ZMod.card,card_image_iff.mpr fi]; omega)
  exact ⟨a,ha,by simpa [ha,sum_image fi] using (U.image f).sum_compl_add_sum id⟩

/-- Directions with the same j-label lie in one physical plane. A single missing
time, equal to zero, makes the missing companion coordinate invariant under shear. -/
theorem propagate_block (hn : Odd n) (hc : S.card+4=n^2) (hor : Horizontal S u t)
    (vac : Vacant S u t) {v w : Plane n}
    (pv : Set.InjOn (transverse u t v) ↑S) (pw : Set.InjOn (transverse u t w) ↑S)
    {j : Fin 4} (parallel : label j v=label j w) (blocked : 0∈S.image (transverse u t v)) :
    (0:Plane n)∈S.image (transverse u t w) := by
  classical
  let P := inPlane S u t v j 0
  have eq : P=inPlane S u t w j 0 := inPlane_eq parallel _
  have pc : P.card+1=n := blocked_plane_single hn hc hor vac pv blocked j
  obtain ⟨a,ha,sum⟩ := single_miss (time_injOn hor v j 0) pc
  have za : (0:ZMod n)=a := mem_singleton.mp (ha ▸ mem_compl.mpr (time_zero_missing vac v j))
  have tsum : ∑ x∈P,t x=0 := by simpa [←za,odd_sum hn] using sum
  let g (s : Plane n) := fun x => companion j (transverse u t s x)
  have calcg (s : Plane n) : ∑ x∈P,g s x = ∑ x∈P,companion j (u x) := by
    simp only [g,companion_project,sum_sub_distrib,←sum_mul,tsum,zero_mul,sub_zero]
  have info (s : Plane n) (proj : Set.InjOn (transverse u t s) ↑S) (eqs : P=inPlane S u t s j 0) :
      ∃ b,(P.image (g s))ᶜ={b} ∧ b+∑ x∈P,companion j (u x)=0 := by
    have inj : Set.InjOn (g s) ↑P := by
      intro x hx y hy e
      rw [eqs] at hx hy
      obtain ⟨xs,ex⟩ := mem_filter.mp hx
      obtain ⟨ys,ey⟩ := mem_filter.mp hy
      apply proj xs ys
      rw [←point_recover j (transverse u t s x),←point_recover j (transverse u t s y)]
      exact congrArg₂ (linePoint j) (ex.trans ey.symm) e
    obtain ⟨b,hb,bv⟩ := single_miss inj pc
    exact ⟨b,hb,by simpa only [calcg,odd_sum hn] using bv⟩
  obtain ⟨b,hb,eb⟩ := info v pv rfl
  obtain ⟨c,hc,ec⟩ := info w pw eq
  have bc := add_right_cancel (eb.trans ec.symm)
  obtain ⟨q,qs,qv⟩ := mem_image.mp blocked
  have zeroLabel : label j (0:Plane n)=0 := by fin_cases j <;> simp [label]
  have zeroComp : companion j (0:Plane n)=0 := by unfold companion; split <;> rfl
  have qp : q∈P := mem_filter.mpr ⟨qs,by rw [qv,zeroLabel]⟩
  have present : (0:ZMod n)∈P.image (g v) := mem_image.mpr ⟨q,qp,by simp [g,qv,zeroComp]⟩
  have same : P.image (g v)=P.image (g w) := compl_injective (hb.trans ((congrArg _ bc).trans hc.symm))
  obtain ⟨r,rp,rw₀⟩ := mem_image.mp (same ▸ present)
  obtain ⟨rs,er⟩ := mem_filter.mp (eq ▸ rp : r∈inPlane S u t w j 0)
  apply mem_image.mpr
  refine ⟨r,rs,?_⟩
  rw [←point_recover j (transverse u t w r),←point_recover j (0:Plane n)]
  exact congrArg₂ (linePoint j) (er.trans zeroLabel.symm) (rw₀.trans zeroComp.symm)

end ToroidalQueens
