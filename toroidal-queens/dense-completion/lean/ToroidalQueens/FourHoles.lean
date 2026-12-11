module
public import ToroidalQueens.Singletons
public import ToroidalQueens.FullLines

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem projected_square (hn : Nat.Coprime n 6) (A : Fin 4 → Plane n) (B : Finset (Plane n))
    (card : B.card=4) (absent : ∀ i,A i∉B) (simple : ∀ j,Function.Injective (label j ∘ A))
    (hits : ∀ j i, (onLine B j (label j (A i))).Nonempty) :
    QuarterSquare (fun i => A i 0) (fun i => A i 1) := by
  obtain ⟨b,bi,br⟩ := enumerate_four B card
  have hit (j i) : ∃ l,label j (b l)=label j (A i) := by
    obtain ⟨q,hq⟩ := hits j i
    obtain ⟨qb,eq⟩ := mem_filter.mp hq
    obtain ⟨l,rfl⟩ := (br _).mp qb
    exact ⟨l,eq⟩
  choose f hf using hit
  have inj (j) : Function.Injective (f j) := by
    intro i k e
    exact simple j ((hf j i).symm.trans (e ▸ hf j k))
  have onto (j) := Finite.surjective_of_injective (inj j)
  apply square_of_trade hn A b (fun i j eq => absent i (eq ▸ (br _).mpr ⟨j,rfl⟩)) simple
  · intro j l m eq
    obtain ⟨i,rfl⟩ := onto j l
    obtain ⟨k,rfl⟩ := onto j m
    exact congrArg (f j) (simple j (((hf j i).symm.trans eq).trans (hf j k)))
  · intro j l
    obtain ⟨i,rfl⟩ := onto j l
    exact ⟨i,hf j i⟩

private theorem shear_square {S : Finset (Cube n)} (hi : IsQueenIndep S)
    (hc : S.card+4=n^2) (hn : Nat.Coprime n 6) (Q : Fin 4 → Cube n)
    (hz : Function.Injective (fun i => Q i 2))
    (prop : ∀ i, Proposed S (drop 2) (fun q => q 2) (Q i 2) (drop 2 (Q i)))
    (blocks : ∀ i v, Signed v → drop 2 (Q i)∈S.image (view 2 (Q i 2) v) ∧
      ∀ j,(S.filter fun q => label j (view 2 (Q i 2) v q)=label j (drop 2 (Q i))).card+1=n)
    (v : Plane n) (hv : Signed v) :
    QuarterSquare (fun i => view 2 0 v (Q i) 0) (fun i => view 2 0 v (Q i) 1) := by
  classical
  let u := drop (n := n) (2:Fin 3)
  let t := fun q : Cube n => q 2
  let f := transverse u t v
  let A := fun i => f (Q i)
  let B := holesOf S f
  have eqf (q) : f q=view 2 0 v q := by
    funext j
    change q ((2:Fin 3).succAbove j)-q 2*v j=q ((2:Fin 3).succAbove j)+(0-q 2)*v j
    ring
  have fi : Set.InjOn f ↑S := by simpa only [funext eqf] using view_injective_on hi 2 0 hv
  have bc : B.card=4 := by
    simp [B,holesOf,card_compl,card_image_iff.mpr fi,Plane,Board,ZMod.card]; omega
  have shift (a : ZMod n) (q) : view 2 a v q=f q+a • v := by
    funext j
    change q ((2:Fin 3).succAbove j)+(a-q 2)*v j=q ((2:Fin 3).succAbove j)-q 2*v j+a*v j
    ring
  have self (i) : view 2 (Q i 2) v (Q i)=drop 2 (Q i) := by funext j; simp [view,drop]
  have absent (i) : A i∉B := by
    obtain ⟨q,qs,hq⟩ := mem_image.mp (blocks i v hv).1
    intro bad
    apply (mem_compl.mp bad)
    refine mem_image.mpr ⟨q,qs,?_⟩
    rw [←self i,shift,shift] at hq
    exact add_right_cancel hq
  let P (j : Fin 4) (i : Fin 4) := inPlane S u t v j (label j (A i))
  have Peq (j i) : P j i=S.filter fun q => label j (view 2 (Q i 2) v q)=label j (drop 2 (Q i)) := by
    ext q
    simp only [P,inPlane,mem_filter]
    apply and_congr_right; intro _
    rw [←self,shift,shift]
    change label j (f q)=label j (f (Q i)) ↔ _
    have add (x y : Plane n) : label j (x+y)=label j x+label j y := by fin_cases j <;> simp [label] <;> ring
    simp only [add,add_left_inj]
  have pc (j i) : (P j i).card+1=n := by rw [Peq]; exact (blocks i v hv).2 j
  have miss (j i) : Q i 2 ∉ (P j i).image t := by
    intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp h
    rw [Peq] at hq
    obtain ⟨qs,h⟩ := mem_filter.mp hq
    have e : q 2=Q i 2 := eq
    apply prop i q qs e j
    have ev : view 2 (Q i 2) v q=drop 2 q := by funext l; simp [view,drop,e]
    rwa [ev] at h
  have simple (j) : Function.Injective (label j ∘ A) := by
    intro i k eq
    change label j (A i)=label j (A k) at eq
    have eqp : P j i=P j k := congrArg (inPlane S u t v j) eq
    have inj := time_injOn (coord_horizontal hi 2) v j (label j (A i))
    have card : ((P j i).image t)ᶜ.card=1 := by
      rw [card_compl,ZMod.card,card_image_iff.mpr (show Set.InjOn t ↑(P j i) from inj)]
      have := pc j i
      omega
    apply hz
    exact card_le_one.mp card.le _ (mem_compl.mpr (miss j i)) _ (mem_compl.mpr (eqp ▸ miss j k))
  have hits (j i) : (onLine B j (label j (A i))).Nonempty := by
    have e := plane_count fi j (label j (A i))
    change (onLine B j (label j (A i))).card+(P j i).card=n at e
    apply card_pos.mp; have := pc j i; omega
  simpa only [A,eqf] using projected_square hn A B bc absent simple hits

theorem four_hole_addable {S : Finset (Cube n)} (hi : IsQueenIndep S) (hc : S.card+4=n^2)
    (hn : Nat.Coprime n 6) : ¬Covered S := by
  intro cov
  have ho := Nat.coprime_two_right.mp (hn.of_dvd_right (by decide : 2∣6))
  obtain ⟨f,fy,fz,fe,fs⟩ := all_four_singletons hi cov hc ho 0
  choose Q eq prop _ hole using fun i => singleton_star hi cov hc ho (fs 1 i)
  have z (i) : Q i 2=f i 1 := eq i
  have y (i) : Q i 1=f i 0 := by
    obtain ⟨j,hj⟩ := (fe _).mp (hole i 0 (by decide))
    have e : j=i := fz ((congrFun hj 1).trans (z i))
    exact (congrFun (e ▸ hj) 0).symm
  have hz : Function.Injective (fun i => Q i 2) := by simpa only [z] using fz
  have hy : Function.Injective (fun i => Q i 1) := by simpa only [y] using fy
  have pp (i) : Proposed S (drop 2) (fun q => q 2) (Q i 2) (drop 2 (Q i)) := by
    rw [z]; exact prop i
  have sq (a : ZMod n) (ha : a=0 ∨ a=1 ∨ a= -1) :
      QuarterSquare (fun i => Q i 0-Q i 2*a) (fun i => Q i 1) := by
    let v : Plane n := ![a,0]
    have hv : Signed v := by intro j; fin_cases j; exact ha; exact Or.inl rfl
    have h := shear_square hi hc hn Q hz pp (fun i => coord_blocks hi cov hc ho (pp i)) v hv
    have ax (i) : view 2 0 v (Q i) 0=Q i 0-Q i 2*a := by change Q i 0+(0-Q i 2)*a=_; ring
    have ay (i) : view 2 0 v (Q i) 1=Q i 1 := by change Q i 1+_*0=_; simp
    simpa only [ax,ay] using h
  exact three_projection_contradiction hn (fun i => Q i 0) _ _ hy hz
    (by simpa using sq 0 (Or.inl rfl))
    (by simpa using sq (-1) (Or.inr (Or.inr rfl)))
    (by simpa using sq 1 (Or.inr (Or.inl rfl)))

theorem four_holes {n h : ℕ} (n3 : 3≤n) (hn : Odd n) (S : Finset (Cube n))
    (hi : IsQueenIndep S) (hc : S.card+h=n^2) (small : h≤4) : HasUniqueFullCompletion S := by
  classical
  have : NeZero n := ⟨by omega⟩
  by_cases few : h<4
  · exact odd_exp_completion hn 1 h S hi hc few
  obtain rfl : h=4 := by omega
  have cop : Nat.Coprime n 6 := by
    have nd : ¬3∣n := fun h => by have := three_divides_cube_gap h hn hi; omega
    exact (Nat.coprime_two_right.mpr hn).mul_right ((Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm)
  have he := four_hole_addable hi hc cop
  unfold Covered at he
  push Not at he
  obtain ⟨P,empty⟩ := he
  have outside : P∉S := fun h => empty _ h ⟨0,fun _ => Or.inl rfl⟩
  obtain ⟨T,⟨st,ht⟩,only⟩ := odd_exp_completion hn 1 3 (insert P S) (insert_indep hi empty)
    (by rw [card_insert_of_notMem outside]; omega) (by decide)
  refine ⟨T,⟨(subset_insert ..).trans st,ht⟩,?_⟩
  rintro V ⟨sv,hv⟩
  apply only V ⟨Finset.insert_subset ?_ sv,hv⟩
  apply full_contains_addable (k := 1) hn sv hv empty
  have eq : V.card=n^2 := hv.2
  omega

end ToroidalQueens
