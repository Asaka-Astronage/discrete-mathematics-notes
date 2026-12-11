module
public import ToroidalQueens.FourHoles

@[expose] public section
namespace ToroidalQueens
open Finset
variable {p n : ℕ} [Fact p.Prime] [NeZero n]

def residueDot (a x : Cube p) : ZMod p := ∑ i,a i*x i

def reduceCube (d : p ∣ n) (x : Cube n) : Cube p := fun i => ZMod.castHom d (ZMod p) (x i)

private def dotHom (a : Cube p) : Cube p →+ ZMod p where
  toFun := residueDot a
  map_zero' := by simp [residueDot]
  map_add' x y := by simp [residueDot,mul_add,sum_add_distrib]

private def reduction (d : p ∣ n) : Cube n →+ Cube p where
  toFun := reduceCube d
  map_zero' := by ext; simp [reduceCube]
  map_add' x y := by funext i; exact map_add (ZMod.castHom d (ZMod p)) _ _

omit [NeZero n] in
theorem dot_comm (a x : Cube p) : residueDot a x=residueDot x a := by simp [residueDot,mul_comm]

private theorem dot_onto {a : Cube p} (ne : a≠0) : Function.Surjective (dotHom a) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j,a j≠0 := by simpa [funext_iff] using ne
  intro b
  refine ⟨fun i => if i=j then b/a j else 0,?_⟩
  change (∑ i,a i*(if i=j then b/a j else 0))=b
  simp [mul_ite]
  field_simp

private theorem uniform_fiber {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (onto : Function.Surjective f) (b : H) :
    (univ.filter fun x => f x=b).card*Fintype.card H=Fintype.card G := by
  classical
  have eq (c : H) : (univ.filter fun x => f x=c).card=(univ.filter fun x => f x=b).card := by
    obtain ⟨z,hz⟩ := onto (b-c)
    apply card_bij (fun x _ => x+z)
    · intro x hx; simp_all
    · exact fun _ _ _ _ e => add_right_cancel e
    · intro y hy
      refine ⟨y-z,?_,by abel⟩
      simp_all
  have sum := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := univ) (f := f) (fun _ _ => mem_univ _)
  rw [sum_congr rfl (fun c _ => eq c)] at sum
  simpa [Nat.mul_comm] using sum.symm

omit [NeZero n] in
theorem residue_kernel_count {a : Cube p} (ne : a≠0) :
    (univ.filter fun b : Cube p => residueDot b a=0).card=p^2 := by
  classical
  have h := uniform_fiber (dotHom a) (dot_onto ne) 0
  change (univ.filter fun b => residueDot a b=0).card*_= _ at h
  simp only [Cube,Board,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_const,card_univ] at h
  simp_rw [dot_comm _ a]
  exact Nat.eq_of_mul_eq_mul_right (Nat.Prime.pos Fact.out) (h.trans (pow_succ p 2))

private def mask (b : Fin 3 → Bool) : Cube n := fun i => if b i then 1 else 0

omit [NeZero n] in
private theorem blocked_frequency (d : p ∣ n) (hp : p<8) (a : Cube p) :
    ∃ w : Cube n, Signed w ∧ (∃ i,w i=1 ∨ w i= -1) ∧ residueDot a (reduceCube d w)=0 := by
  let f (b : Fin 3 → Bool) := residueDot a (mask b)
  obtain ⟨b,c,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using hp)
  let w : Cube n := mask b-mask c
  refine ⟨w,?_,?_,?_⟩
  · intro i; cases x : b i <;> cases y : c i <;> simp [w,mask,x,y]
  · obtain ⟨i,di⟩ : ∃i,b i≠c i := by simpa [funext_iff] using ne
    refine ⟨i,?_⟩
    cases x : b i <;> cases y : c i <;> simp_all [w,mask]
  · have eq : reduceCube d w=mask b-mask c := by
      funext i; cases x : b i <;> cases y : c i <;> simp only [reduceCube,w,mask,Pi.sub_apply,x,y,Bool.false_eq_true,ite_false,ite_true,map_sub,map_zero,map_one]
    rw [eq]
    change dotHom a (mask b-mask c)=0
    rw [map_sub,sub_eq_zero]
    exact e

theorem residue_plane_capacity {m : ℕ} (nm : n=p*m) (hp : p<8)
    {S : Finset (Cube n)} (hi : IsQueenIndep S) {a : Cube p} (ne : a≠0) (b : ZMod p)
    (d : p ∣ n) :
    (S.filter fun x => residueDot a (reduceCube d x)=b).card ≤ p*m^2 := by
  classical
  let f := (dotHom a).comp (reduction d)
  have onto : Function.Surjective f := (dot_onto ne).comp (by
    intro y
    choose x hx using fun i => ZMod.castHom_surjective d (y i)
    exact ⟨x,funext hx⟩)
  let E := univ.filter fun q : Cube n => f q=b
  let U := S.filter fun q => f q=b
  have count := uniform_fiber f onto b
  change E.card*_= _ at count
  simp only [Cube,Board,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_const,card_univ] at count
  obtain ⟨w,hw,⟨j,hj⟩,zero⟩ := blocked_frequency d hp a
  let g (q : Cube n × ZMod n) := q.1+q.2 • w
  have add (q : Cube n) (t : ZMod n) : f (q+t • w)=f q := by
    rw [map_add]
    have e : f (t • w)=(ZMod.castHom d (ZMod p) t)*residueDot a (reduceCube d w) := by
      change (∑ i,a i*(ZMod.castHom d (ZMod p) (t*w i)))= _*∑ i,a i*(reduceCube d w i)
      simp only [reduceCube,map_mul,mul_sum,mul_left_comm]
    rw [e,zero,mul_zero,add_zero]
  have bound := card_le_card_of_injOn (s := U ×ˢ univ) (t := E) g
    (fun q h => mem_filter.mpr ⟨mem_univ _,(add ..).trans (mem_filter.mp (mem_product.mp h).1).2⟩) (by
      rintro ⟨x,s⟩ hx ⟨y,t⟩ hy e
      have eq (i) := congrFun e i
      change ∀ i,x i+s*w i=y i+t*w i at eq
      have same : x=y := by
        apply hi (mem_filter.mp (mem_product.mp hx).1).1 (mem_filter.mp (mem_product.mp hy).1).1
        refine ⟨t-s,fun i => ?_⟩
        rcases hw i with h|h|h
        · left; simpa [h] using eq i
        · right; left; have e := eq i; rw [h] at e; linear_combination e
        · right; right; have e := eq i; rw [h] at e; linear_combination e
      subst y
      have he := add_left_cancel (eq j)
      rcases hj with h|h <;> simp [h] at he <;> simp [he])
  simp only [card_product,card_univ,ZMod.card] at bound
  change U.card ≤ p*m^2
  have pos := NeZero.pos n
  apply Nat.le_of_mul_le_mul_right (c := n)
  · apply le_trans bound
    apply Nat.le_of_mul_le_mul_right (c := p)
    · rw [count,nm]; exact le_of_eq (by ring)
    · exact Nat.Prime.pos Fact.out
  · exact pos

end ToroidalQueens
