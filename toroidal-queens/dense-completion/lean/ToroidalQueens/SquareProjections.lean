module
public import ToroidalQueens.SquareTrade
public import ToroidalQueens.Propagation

@[expose] public section
namespace ToroidalQueens
variable {n : ℕ}

theorem two_labels_determine (hn : Odd n) {p q : Board 2 n} {j k : Fin 4}
    (ne : j≠k) (a : label j p=label j q) (b : label k p=label k q) : p=q := by
  have cancel (u v : ZMod n) (h : 2*u=2*v) : u=v := by
    have e : (u-v)+(u-v)=0 := by linear_combination h
    exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).mp e)
  funext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> fin_cases j <;> fin_cases k
  all_goals try exact (ne rfl).elim
  all_goals simp [label] at a b
  all_goals first
    | assumption
    | linear_combination a+b
    | linear_combination a-b
    | linear_combination b-a
    | (apply cancel; linear_combination a+b)
    | (apply cancel; linear_combination a-b)
    | (apply cancel; linear_combination b-a)

private theorem match_labels {a b : Fin 4 → ZMod n} (hb : Function.Injective b)
    (cover : ∀ i, ∃ j, b i=a j) : ∃ e : Equiv.Perm (Fin 4), ∀ i,b i=a (e i) := by
  choose f hf using cover
  have inj : Function.Injective f := by
    intro i j eq
    apply hb
    rw [hf,hf j,eq]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

/-- A planar trade has two disjoint four-point sets with equal, simple images
under all four labels. The first set is closed under a centered quarter turn. -/
theorem square_of_trade (hn : Nat.Coprime n 6) (A B : Fin 4 → Board 2 n)
    (disj : ∀ i j,A i≠B j)
    (simpleA : ∀ j,Function.Injective (label j ∘ A))
    (simpleB : ∀ j,Function.Injective (label j ∘ B))
    (cover : ∀ j i,∃ l,label j (B i)=label j (A l)) :
    QuarterSquare (fun i => A i 0) (fun i => A i 1) := by
  classical
  have ho : Odd n := by
    have h := hn.of_dvd_right (by decide : 2∣6)
    exact Nat.coprime_two_right.mp h
  choose e he using fun j => match_labels (simpleB j) (cover j)
  let f (j : Fin 4) := (e 0).symm.trans (e j)
  let C (i : Fin 4) := B ((e 0).symm i)
  have atLabel (j i : Fin 4) : label j (C i)=label j (A (f j i)) := he j _
  have f0 (i) : f 0 i=i := (e 0).apply_symm_apply i
  have unique (i j k : Fin 4) (jk : j≠k) : f j i≠f k i := by
    intro eq
    apply disj (f j i) ((e 0).symm i)
    exact (two_labels_determine ho jk (atLabel j i) (eq ▸ atLabel k i)).symm
  have x (i) : C i 0=A i 0 := by have h := atLabel 0 i; rw [f0] at h; exact h
  have y (i) : C i 1=A (f 1 i) 1 := atLabel 1 i
  apply quarter_turn_trade hn _ _ (simpleA 0) (f 1) (f 2) (f 3)
  · intro i
    have u (j : Fin 4) (hj : j≠0) : f j i≠i := by simpa only [f0] using unique i j 0 hj
    exact ⟨u 1 (by decide),u 2 (by decide),u 3 (by decide),unique _ _ _ (by decide),
      unique _ _ _ (by decide),unique _ _ _ (by decide)⟩
  · intro i
    change A i 0+A (f 1 i) 1=_
    rw [←x,←y]
    exact atLabel 2 i
  · intro i
    change A i 0-A (f 1 i) 1=_
    rw [←x,←y]
    exact atLabel 3 i

/-- Three different shears cannot simultaneously be quarter squares with the
same four distinct ordinates and four distinct layer heights. -/
theorem three_projection_contradiction (hn : Nat.Coprime n 6)
    (x y z : Fin 4 → ZMod n) (hy : Function.Injective y) (hz : Function.Injective z)
    (sq₀ : QuarterSquare x y)
    (sqPlus : QuarterSquare (fun i => x i+z i) y)
    (sqMinus : QuarterSquare (fun i => x i-z i) y) : False := by
  classical
  have unit : IsUnit (4 : ZMod n) := by
    exact (ZMod.isUnit_iff_coprime 4 n).mpr ((hn.symm.pow_left 2).of_dvd_left (by decide))
  have ci {u : Fin 4 → ZMod n} (hu : Function.Injective u) : Function.Injective (center4 u) := by
    intro i j h
    exact hu (unit.mul_right_inj.mp (sub_left_inj.mp h))
  obtain ⟨i,zi⟩ : ∃ i,center4 z i ≠ 0 := by
    by_contra! h
    exact (by decide : (0:Fin 4)≠1) (ci hz ((h 0).trans (h 1).symm))
  let Y := center4 y
  obtain ⟨r,cycle,hr⟩ := sq₀
  let opp := r (r i)
  have yo : Y opp= -Y i := (hr (r i)).2.trans (hr i).1
  let pool := (Finset.univ.image Y).erase (Y i) |>.erase (Y opp)
  have yi : Y i≠Y opp := fun e => (cycle i).2.1 (ci hy e)
  have bound : pool.card=2 := by
    have mem (j) : Y j ∈ Finset.univ.image Y := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hc := Finset.card_image_of_injective Finset.univ (show Function.Injective Y from ci hy)
    simp [pool,Finset.card_erase_of_mem,mem,yi.symm,hc]
  have allowed {u} (sq : QuarterSquare u y) : center4 u i ∈ pool := by
    obtain ⟨f,cf,hf⟩ := sq
    have eq : f (f i)=opp := ci hy (((hf (f i)).2.trans (hf i).1).trans yo.symm)
    rw [←(hf i).2]
    change Y (f i) ∈ pool
    simp only [pool,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun e => (cf i).2.2.2.1 ((ci hy e).trans eq.symm),
      fun e => (cf i).1 (ci hy e).symm,⟨_,rfl⟩⟩
  have a := allowed (show QuarterSquare x y from ⟨r,cycle,hr⟩)
  have b := allowed sqPlus
  have c := allowed sqMinus
  let X := center4 x i
  let Z := center4 z i
  have ep : center4 (fun j => x j+z j) i=X+Z := by simp [X,Z,center4]; ring
  have em : center4 (fun j => x j-z j) i=X-Z := by simp [X,Z,center4]; ring
  rw [ep] at b
  rw [em] at c
  have nz : Z ≠ 0 := zi
  have diff : X+Z ≠ X-Z := by
    intro e
    apply nz
    apply (ZMod.isUnit_iff_coprime 2 n |>.mpr (hn.symm.of_dvd_left (by decide))).mul_right_inj.mp
    linear_combination e
  have sub : {X,X+Z,X-Z} ⊆ pool := Finset.insert_subset a (Finset.insert_subset b (Finset.singleton_subset_iff.mpr c))
  have := Finset.card_le_card sub
  have e₁ : X ≠ X+Z := by intro e; apply nz; linear_combination -e
  have e₂ : X ≠ X-Z := by intro e; apply nz; linear_combination e
  rw [Finset.card_insert_of_notMem (by simpa using And.intro e₁ e₂),Finset.card_pair diff,bound] at this
  omega

end ToroidalQueens
