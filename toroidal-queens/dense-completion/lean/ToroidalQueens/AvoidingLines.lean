module
public import ToroidalQueens.HigherDim

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ}

private def bits {d : ℕ} (b : Fin d → Bool) : Board d n := fun j => if b j then 1 else 0

private theorem anchored {x : Board 3 n} (h : Aligned x 0) {j} (nz : x j≠0) (i) :
    x i=0 ∨ x i=x j ∨ x i= -x j := by
  obtain ⟨t,ht⟩ := h
  have a := ht j; have b := ht i
  simp only [Pi.zero_apply,zero_add,zero_sub] at a b
  rcases a.resolve_left nz with a|a <;> rcases b with b|b|b <;> simp [a,b]

private theorem two_choices (cop : Nat.Coprime n 15) (x : Cube n)
    (na : x 0≠0) (nb : x 1≠0) (ne : x 0≠x 1) (neg : x 0≠ -x 1) :
    ∃ a b : Fin 3 → Bool,a≠b ∧ (∃ i,a i=true) ∧ (∃ i,b i=true) ∧
      (∀ s : ZMod n,¬Aligned (x+s • bits a) 0) ∧ ∀ s : ZMod n,¬Aligned (x+s • bits b) 0 := by
  let X : Fin 3 → Bool := ![true,false,false]
  let Y : Fin 3 → Bool := ![false,true,false]
  let Z : Fin 3 → Bool := ![false,false,true]
  let A : Fin 3 → Bool := ![true,false,true]
  let B : Fin 3 → Bool := ![false,true,true]
  have goodZ (s : ZMod n) : ¬Aligned (x+s • bits Z) 0 := by
    intro h
    have e := anchored h (j := 1) (by simpa [Z,bits] using nb) 0
    simp [Z,bits,na,ne,neg] at e
  by_cases z : x 2=0
  · have twice {a b t : ZMod n} (an : a≠0) (ab : a≠b) (anb : a≠ -b)
        (h : t=0 ∨ t=b ∨ t= -b) (k : a+t=0 ∨ a+t=b ∨ a+t= -b) : a=2*b ∨ a= -(2*b) := by
      rcases h with rfl|rfl|rfl <;> rcases k with k|k|k <;> grind
    by_cases ga : ∀ s : ZMod n,¬Aligned (x+s • bits A) 0
    · exact ⟨Z,A,by decide,⟨2,rfl⟩,⟨0,rfl⟩,goodZ,ga⟩
    push Not at ga
    obtain ⟨s,h⟩ := ga
    have len := anchored h (j := 1) (by simpa [A,bits] using nb)
    have aa := twice (t := s) na ne neg (by simpa [A,bits,z] using len 2) (by simpa [A,bits] using len 0)
    refine ⟨Z,B,by decide,⟨2,rfl⟩,⟨1,rfl⟩,goodZ,?_⟩
    intro t ht
    have len := anchored ht (j := 0) (by simpa [B,bits] using na)
    have bn : x 1≠ -x 0 := fun e => neg (by rw [e,neg_neg])
    have bb := twice (t := t) nb ne.symm bn (by simpa [B,bits,z] using len 2) (by simpa [B,bits] using len 1)
    have u3 : IsUnit (3:ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr (cop.symm.of_dvd_left (by decide))
    have u5 : IsUnit (5:ZMod n) := (ZMod.isUnit_iff_coprime 5 n).mpr (cop.symm.of_dvd_left (by decide))
    apply na
    rcases aa with aa|aa <;> rcases bb with bb|bb
    · apply u3.mul_right_inj.mp; linear_combination -aa-2*bb
    · apply u5.mul_right_inj.mp; linear_combination aa+2*bb
    · apply u5.mul_right_inj.mp; linear_combination aa-2*bb
    · apply u3.mul_right_inj.mp; linear_combination -aa+2*bb
  · by_cases same : x 2=x 0 ∨ x 2= -x 0
    · refine ⟨Z,X,by decide,⟨2,rfl⟩,⟨0,rfl⟩,goodZ,?_⟩
      intro s h
      have e := anchored h (j := 1) (by simpa [X,bits] using nb) 2
      simp [X,bits,z] at e
      rcases same with h|h <;> rcases e with e|e <;> grind
    · refine ⟨Z,Y,by decide,⟨2,rfl⟩,⟨1,rfl⟩,goodZ,?_⟩
      intro s h
      have e := anchored h (j := 0) (by simpa [Y,bits] using na) 2
      exact same (by simpa [Y,bits,z] using e)

abbrev AvoidIndex (k : ℕ) := (Bool × (Fin k → Fin 3)) ⊕ DirCode k

theorem avoiding_count (k : ℕ) : Fintype.card (AvoidIndex k)=2*3^k+M k := by
  rw [←code_count k]
  simp [AvoidIndex]

theorem avoiding_count_gt (k : ℕ) : M (k+1)<Fintype.card (AvoidIndex k) := by
  rw [avoiding_count,M_succ]
  have := twice_M k
  omega

private theorem reorder {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) (ne : i≠j) :
    ∃ e : Equiv.Perm (Fin d),e ⟨0,by omega⟩=i ∧ e ⟨1,by omega⟩=j := by
  let z : Fin d := ⟨0,by omega⟩
  let o : Fin d := ⟨1,by omega⟩
  let s := Equiv.swap z i
  let b := s.symm j
  have sz : s z=i := Equiv.swap_apply_left .. 
  have zb : z≠b := by intro e; apply ne; rw [←sz,e]; exact s.apply_symm_apply j
  have zo : z≠o := by intro h; have e := congrArg Fin.val h; exact Nat.zero_ne_one e
  refine ⟨(Equiv.swap o b).trans s,?_,?_⟩
  · change s (Equiv.swap o b z)=i
    rw [Equiv.swap_apply_of_ne_of_ne zo zb,sz]
  · change s (Equiv.swap o b o)=j
    rw [Equiv.swap_apply_left]; exact s.apply_symm_apply j

/-- D_m oriented representatives of distinct signed lines avoiding every signed
line through the origin, for m = k+3. Nonparallelism includes nonunit steps. -/
theorem lines_avoiding_pencil {k : ℕ} (hn : Odd n) (cop : Nat.Coprime n 15)
    (x : Board (3+k) n) (off : ¬Aligned x 0) :
    ∃ w : AvoidIndex k → Board (3+k) n,
      (∀ a,Signed (w a) ∧ ∃ j,w a j=1) ∧
      (∀ a b (s t : ZMod n),s≠0 → t≠0 → s • w a=t • w b → a=b) ∧
      ∀ a (s : ZMod n),¬Aligned (x+s • w a) 0 := by
  classical
  obtain ⟨i,j,ni,nj,ne,neg⟩ := off_pencil_pair off
  obtain ⟨e,ei,ej⟩ := reorder (by omega : 2 ≤ 3+k) i j (fun h => ne (congrArg x h))
  let X : Cube n := fun l => x (e (l.castAdd k))
  have xi : X 0=x i := congrArg x ei
  have xj : X 1=x j := congrArg x ej
  obtain ⟨A,B,ab,ua,ub,ga,gb⟩ := two_choices cop X (xi ▸ ni) (xj ▸ nj)
    (by rwa [xi,xj]) (by rwa [xi,xj])
  let top (b : Bool) := if b then A else B
  have topUnit (b) : ∃ l,top b l=true := by cases b <;> simp_all [top]
  let W : AvoidIndex k → Board (3+k) n := fun a => match a with
    | .inl (b,c) => Fin.append (bits (top b)) (fun j => symbol (c j))
    | .inr v => Fin.append (0:Cube n) (codedDir v)
  refine ⟨fun a l => W a (e.symm l),?_,?_,?_⟩
  · intro a
    have h : Signed (W a) ∧ ∃ l,W a l=1 := by
      rcases a with ⟨b,c⟩|v
      · obtain ⟨l,hl⟩ := topUnit b
        refine ⟨fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j,⟨l.castAdd k,by simp [W,bits,hl]⟩⟩
        · cases h : top b i <;> simp [W,bits,h]
        · simp only [W,Fin.append_right]; generalize c i=d
          fin_cases d <;> simp [symbol]
      · refine ⟨fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j,⟨Fin.natAdd 3 v.1,by simp [W]⟩⟩
        · simp [W]
        · simpa [W] using code_signed (n := n) v i
    obtain ⟨l,hl⟩ := h.2
    exact ⟨fun l => h.1 _,e l,by simpa using hl⟩
  · intro a b s t ns nt eq
    have atW (l) : s*W a l=t*W b l := by simpa using congrFun eq (e l)
    rcases a with ⟨a,c⟩|v <;> rcases b with ⟨b,c'⟩|v'
    · have htop (l : Fin 3) : s*(if top a l then 1 else 0) = t*(if top b l then 1 else 0) := by
        simpa [W,bits] using atW (l.castAdd k)
      have te : top a=top b := by
        funext l
        have g := htop l
        cases ha : top a l <;> cases hb : top b l <;> simp_all only [Bool.false_eq_true, ↓reduceIte, mul_zero,mul_one,ne_eq,eq_comm]
      have ab' : a=b := by cases a <;> cases b <;> simp_all [top]
      subst b
      obtain ⟨l,hl⟩ := topUnit a
      have st : s=t := by simpa [hl] using htop l
      subst t
      have cc : c=c' := by
        funext l
        have g : s*symbol (c l)=s*symbol (c' l) := by simpa [W] using atW (Fin.natAdd 3 l)
        have neq := ZMod.ne_neg_self hn ns
        generalize c l=x at g ⊢
        generalize c' l=y at g ⊢
        fin_cases x <;> fin_cases y <;> simp [symbol] at g <;> grind
      rw [cc]
    · obtain ⟨l,hl⟩ := topUnit a
      have h := atW (l.castAdd k)
      simp [W,bits,hl,ns] at h
    · obtain ⟨l,hl⟩ := topUnit b
      have h := atW (l.castAdd k)
      simp [W,bits,hl,nt,eq_comm] at h
    · exact congrArg Sum.inr (code_separates hn ns nt (fun l => by simpa [W] using atW (Fin.natAdd 3 l)))
  · intro a s h
    obtain ⟨t,ht⟩ := h
    have restrict (l : Fin 3) : X l+s*W a (l.castAdd k)=0 ∨ X l+s*W a (l.castAdd k)=t ∨ X l+s*W a (l.castAdd k)= -t := by
      simpa [X] using ht (e (l.castAdd k))
    rcases a with ⟨b,c⟩|v
    · have h : Aligned (X+s • bits (top b)) 0 := ⟨t,fun l => by simpa [W] using restrict l⟩
      cases b
      · exact gb s h
      · exact ga s h
    · have h : Aligned X 0 := ⟨t,fun l => by simpa [W] using restrict l⟩
      have v := anchored h (j := 1) (xj ▸ nj) 0
      simp [xi,xj,ni,ne,neg] at v

end ToroidalQueens
