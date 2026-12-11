module
public import ToroidalQueens.Obstruction

@[expose] public section
namespace ToroidalQueens
open Finset
variable {d n : ℕ}

abbrev DirCode (d : ℕ) := Σ i : Fin d, Fin i.val → Fin 3

def symbol (c : Fin 3) : ZMod n := ![0,1,-1] c

def codedDir (v : DirCode d) : Board d n := fun j =>
  if h : j.val<v.1.val then symbol (v.2 ⟨j.val,h⟩) else if j=v.1 then 1 else 0

theorem code_count (d : ℕ) : Fintype.card (DirCode d)=M d := by
  have e (k : ℕ) : 2*(∑ i : Fin k, 3^i.val)+1=3^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,pow_succ]; omega
  simp [DirCode,Fintype.card_sigma]
  have := e d; have := twice_M d; omega

theorem code_signed (j : DirCode d) : Signed (codedDir (n := n) j) := by
  intro i; unfold codedDir
  split
  · generalize j.2 _ = a
    fin_cases a <;> simp [symbol]
  · split <;> simp

@[simp] theorem code_at (v : DirCode d) : codedDir (n := n) v v.1=1 := by simp [codedDir]

theorem code_separates (hn : Odd n) {u v : DirCode d} {s t : ZMod n} (hs : s≠0) (ht : t≠0)
    (eq : ∀ j,s*codedDir u j=t*codedDir v j) : u=v := by
  rcases u with ⟨i,a⟩; rcases v with ⟨j,b⟩
  have ij : i=j := by
    rcases lt_trichotomy i j with lt|equal|gt
    · have h := eq j
      simp [codedDir,lt.not_gt,lt.ne.symm] at h
      exact (ht h.symm).elim
    · exact equal
    · have h := eq i
      simp [codedDir,gt.not_gt,gt.ne.symm] at h
      exact (hs h).elim
  subst j
  have e : s=t := by simpa [codedDir] using eq i
  subst t
  congr 1
  funext l
  have e := eq (⟨l.val,by omega⟩ : Fin d)
  simp only [codedDir,dite_eq_left l.isLt] at e
  change s*symbol (a l)=s*symbol (b l) at e
  have ne := ZMod.ne_neg_self hn hs
  generalize a l=x at e ⊢
  generalize b l=y at e ⊢
  fin_cases x <;> fin_cases y <;> simp [symbol] at e <;> grind

/-- Off the signed pencil, two nonzero coordinates have unequal absolute signs. -/
theorem off_pencil_pair {x : Board d n} (off : ¬Aligned x 0) :
    ∃ i j, x i≠0 ∧ x j≠0 ∧ x i≠x j ∧ x i≠ -x j := by
  classical
  by_contra! h
  apply off
  by_cases all : ∀ i,x i=0
  · exact ⟨0,fun i => Or.inl (all i)⟩
  obtain ⟨i,hi⟩ := not_forall.mp all
  refine ⟨x i,fun j => ?_⟩
  by_cases z : x j=0
  · exact Or.inl z
  by_cases e : x j=x i
  · exact Or.inr (Or.inl (by simpa using e))
  · exact Or.inr (Or.inr (by simpa using h j i z hi e))

theorem axis_avoids_pencil (hd : 3≤d) {x : Board d n} (off : ¬Aligned x 0) :
    ∃ w : Board d n, Signed w ∧ (∃ i,w i=1) ∧ ∀ s : ZMod n,¬Aligned (x+s • w) 0 := by
  obtain ⟨i,j,hi,hj,ne,neg⟩ := off_pencil_pair off
  obtain ⟨k,ki,kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hd
  let w : Board d n := fun l => if l=k then 1 else 0
  refine ⟨w,(fun l => by by_cases e : l=k <;> simp [w,e]),⟨k,by simp [w]⟩,?_⟩
  rintro s ⟨t,h⟩
  have a := h i; have b := h j
  simp [w,ki.symm,kj.symm,hi,hj] at a b
  rcases a with a|a <;> rcases b with b|b <;> simp_all

theorem pencil_code {x : Board d n} (nonzero : x≠0) (h : Aligned x 0) :
    ∃ v : DirCode d, ∃ s : ZMod n,x=s • codedDir v := by
  classical
  let supp := univ.filter fun j => x j≠0
  obtain ⟨j,hj⟩ : ∃j,x j≠0 := by simpa [funext_iff] using nonzero
  have ne : supp.Nonempty := ⟨j,by simp [supp,hj]⟩
  let i := supp.max' ne
  have xi : x i≠0 := (mem_filter.mp (Finset.max'_mem supp ne)).2
  obtain ⟨t,ht⟩ := h
  have digit (l) : ∃ b : Fin 3,x l=x i*symbol b := by
    have a := ht l; have b := ht i
    simp only [Pi.zero_apply,zero_add,zero_sub] at a b
    rcases b.resolve_left xi with b|b <;> rcases a with a|a|a
    all_goals first | exact ⟨0,by simpa [symbol] using a⟩
                    | exact ⟨1,by simpa [symbol,b] using a⟩
                    | exact ⟨2,by simpa [symbol,b] using a⟩
  choose c hc using digit
  let v : DirCode d := ⟨i,fun l => c ⟨l.val,by omega⟩⟩
  refine ⟨v,x i,funext fun l => ?_⟩
  rcases lt_trichotomy l i with lt|rfl|gt
  · simpa [v,codedDir,lt] using hc l
  · simp [v,codedDir]
  · have zero : x l=0 := by
      by_contra h
      have := Finset.le_max' supp l (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact gt.not_ge this
    simp [v,codedDir,gt.not_gt,gt.ne.symm,zero]

end ToroidalQueens
