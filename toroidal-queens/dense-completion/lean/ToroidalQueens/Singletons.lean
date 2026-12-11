module
public import ToroidalQueens.Tilted
public import ToroidalQueens.FourGraph

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n] {S : Finset (Cube n)}

def IsSingle (S : Finset (Cube n)) (i : Fin 3) (b : ZMod n) :=
  (level S (fun q => q i) b).card+1=n

theorem enumerate_four {β : Type*} (B : Finset β) (hc : B.card=4) :
    ∃ f : Fin 4 → β, Function.Injective f ∧ ∀ b, b∈B ↔ ∃ i,f i=b := by
  let e := (B.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1,Subtype.val_injective.comp e.injective,fun b => ⟨?_,?_⟩⟩
  · intro h
    exact ⟨e.symm ⟨b,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  · rintro ⟨i,rfl⟩
    exact (e i).2

private theorem fiber_single {β γ : Type*} [DecidableEq γ] {B : Finset β}
    {f : Fin 4 → β} (fi : Function.Injective f) (cover : ∀ b,b∈B ↔ ∃ i,f i=b)
    (g : β → γ) (i) :
    SingleAt (g ∘ f) i ↔ (B.filter fun b => g b=g (f i)).card=1 := by
  classical
  constructor
  · intro h
    have eq : (B.filter fun b => g b=g (f i))={f i} := by
      ext b
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hb,e⟩
        obtain ⟨j,rfl⟩ := (cover _).mp hb
        exact congrArg f (h j e)
      · rintro rfl
        exact ⟨(cover _).mpr ⟨i,rfl⟩,rfl⟩
    simp [eq]
  · intro count j e
    apply fi
    exact card_le_one.mp count.le _ (mem_filter.mpr ⟨(cover _).mpr ⟨j,rfl⟩,e⟩) _
      (mem_filter.mpr ⟨(cover _).mpr ⟨i,rfl⟩,rfl⟩)

theorem axial_counts (hi : IsQueenIndep S) (i : Fin 3) (j : Fin 4) (c : ZMod n) :
    (onLine (holesOf S (drop i)) j c).card+(level S (fun q => label j (drop i q)) c).card=n := by
  let u := drop (n := n) i
  let t := fun _ : Cube n => (0:ZMod n)
  have eq : transverse u t 0=u := by funext q; simp [transverse,t]
  have inj : Set.InjOn (transverse u t 0) ↑S := by rw [eq]; exact drop_injOn hi i
  simpa only [inPlane,level,eq] using plane_count inj j c

private theorem axial_data (hi : IsQueenIndep S) (hc : S.card+4=n^2) (i : Fin 3) :
    ∃ f : Fin 4 → Plane n, Function.Injective f ∧
      (∀ b,b∈holesOf S (drop i) ↔ ∃ j,f j=b) ∧
      ∀ (j : Fin 4) k, SingleAt (label j ∘ f) k ↔
        (level S (fun q => label j (drop i q)) (label j (f k))).card+1=n := by
  have c : (holesOf S (drop i)).card=4 := by
    simp [holesOf,card_compl,card_image_iff.mpr (drop_injOn hi i),Board,ZMod.card]; omega
  obtain ⟨f,fi,fe⟩ := enumerate_four _ c
  refine ⟨f,fi,fe,fun j k => ?_⟩
  rw [fiber_single fi fe]
  have e := axial_counts hi i j (label j (f k))
  change (onLine (holesOf S (drop i)) j (label j (f k))).card=1 ↔ _
  omega

omit [NeZero n] in
private theorem pair_sep {f : Fin 4 → Plane n} (fi : Function.Injective f) :
    ∀ i j, f i 0=f j 0 → f i 1=f j 1 → i=j := by
  intro i j x y
  apply fi; funext k
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> assumption

theorem exists_coordinate_single (hi : IsQueenIndep S) (cov : Covered S) (hc : S.card+4=n^2) (hn : Odd n) :
    ∃ i a,IsSingle S i a := by
  obtain ⟨f,fi,_,deg⟩ := axial_data hi hc 2
  rcases rectangle_singleton hn (fun i => f i 0) (fun i => f i 1) (pair_sep fi) with h|h|h
  · obtain ⟨i,h⟩ := h
    exact ⟨0,_,(deg 0 i).mp h⟩
  · obtain ⟨i,h⟩ := h
    exact ⟨1,_,(deg 1 i).mp h⟩
  · obtain ⟨i,h⟩ := h
    exact tilted_single_gives_coordinate hi cov hc hn ((deg 2 i).mp h)

theorem singleton_star (hi : IsQueenIndep S) (cov : Covered S) (hc : S.card+4=n^2)
    (hn : Odd n) {i a} (one : IsSingle S i a) :
    ∃ P : Cube n, P i=a ∧ Proposed S (drop i) (fun x => x i) a (drop i P) ∧
      (∀ j,IsSingle S j (P j)) ∧ (∀ j,j≠i → drop j P∈holesOf S (drop j)) := by
  obtain ⟨p,prop⟩ := one_proposal (coord_horizontal hi i) hn one
  let P := plug i a p
  have pi : P i=a := plug_at ..
  have pd : drop i P=p := funext fun _ => plug_other ..
  have s0 : Signed (0:Plane n) := fun _ => Or.inl rfl
  have cnt := (coord_blocks hi cov hc hn prop 0 s0).2
  have vw (q : Cube n) : view i a 0 q=drop i q := by funext j; simp [view,drop]
  refine ⟨P,pi,pd ▸ prop,?_,?_⟩
  · intro j
    by_cases e : j=i
    · simpa only [e,pi] using one
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
    change (level S _ _).card+1=n
    rw [show P (i.succAbove l)=p l from plug_other ..]
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl
    · simpa [vw,level,label,drop] using cnt 0
    · simpa [vw,level,label,drop] using cnt 1
  · intro j ne
    apply mem_compl.mpr
    intro h
    obtain ⟨q,qs,e⟩ := mem_image.mp h
    have same (l) (h : l≠j) : q l=P l := by
      obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
      exact congrFun e b
    obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq ne
    let k : Fin 2 := 1-b
    have kb : k≠b := by fin_cases b <;> decide
    have ck : i.succAbove k≠j := by rw [←hb]; exact Fin.succAbove_right_injective.ne kb
    have atK : drop i q k=p k := (same _ ck).trans (plug_other ..)
    have sameT := (same i ne.symm).trans pi
    rcases (show k=0 ∨ k=1 by omega) with e|e
    · rw [e] at atK
      exact prop q qs sameT 0 atK
    · rw [e] at atK
      exact prop q qs sameT 1 atK

theorem all_four_singletons (hi : IsQueenIndep S) (cov : Covered S) (hc : S.card+4=n^2)
    (hn : Odd n) (i : Fin 3) :
    ∃ f : Fin 4 → Plane n, Function.Injective (fun k => f k 0) ∧ Function.Injective (fun k => f k 1) ∧
      (∀ b,b∈holesOf S (drop i) ↔ ∃ j,f j=b) ∧ ∀ l k,IsSingle S (i.succAbove l) (f k l) := by
  obtain ⟨f,fi,fe,deg⟩ := axial_data hi hc i
  have D (l : Fin 2) (k) : SingleAt (fun j => f j l) k ↔ IsSingle S (i.succAbove l) (f k l) := by
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl
    · exact deg 0 k
    · exact deg 1 k
  have transfer (l m : Fin 2) (k) (h : SingleAt (fun j => f j l) k) :
      SingleAt (fun j => f j m) k := by
    obtain ⟨P,eq,_,sing,holes⟩ := singleton_star hi cov hc hn ((D l k).mp h)
    obtain ⟨j,hj⟩ := (fe _).mp (holes i (Fin.succAbove_ne i l).symm)
    have jk : j=k := h j ((congrFun hj l).trans eq)
    apply (D m k).mpr
    have e : f k m=P (i.succAbove m) := congrFun (jk ▸ hj) m
    rw [e]; exact sing _
  obtain ⟨j,a,sa⟩ := exists_coordinate_single hi cov hc hn
  obtain ⟨P,_,_,star,_⟩ := singleton_star hi cov hc hn sa
  obtain ⟨Q,eq,_,_,holes⟩ := singleton_star hi cov hc hn (star (i.succAbove 0))
  obtain ⟨k,hk⟩ := (fe _).mp (holes i (Fin.succAbove_ne i 0).symm)
  have e : f k 0=P (i.succAbove 0) := (congrFun hk 0).trans eq
  have all := matching_singletons (fun k => f k 0) (fun k => f k 1) (pair_sep fi)
    (fun k => ⟨transfer 0 1 k,transfer 1 0 k⟩) ⟨k,(D 0 k).mpr (e ▸ star _)⟩
  have A (l k) := transfer 0 l k (all k)
  exact ⟨f,fun j k h => all k j h,fun j k h => A 1 k j h,fe,fun l k => (D l k).mp (A l k)⟩

end ToroidalQueens
