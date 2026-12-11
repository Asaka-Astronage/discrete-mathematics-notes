module
public import ToroidalQueens.FourHoles
public import ToroidalQueens.CriticalPencil
public import ToroidalQueens.HeavyBox

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n k : ℕ} [NeZero n]

theorem M_succ (d : ℕ) : M (d+1)=3*M d+1 := by
  have a := twice_M d; have b := twice_M (d+1); rw [pow_succ] at b; omega

private theorem maximal_trade_gap (hn : Odd n) {S T : Finset (Board (k+1) n)} (sub : S⊆T)
    (full : IsFull T) {P} (empty : ∀ q∈S,¬Aligned q P) (small : T.card-S.card < M (k+1)) : P∈T := by
  classical
  by_contra outside
  choose t ht using fun j : DirCode (k+1) => full_line_hits full P (codedDir j) (code_signed j) ⟨j.1,code_at j⟩
  let f (j : DirCode (k+1)) := P+t j • codedDir j
  have nz (j) : t j≠0 := by intro z; exact outside (by simpa [z] using ht j)
  have inj : Function.Injective f := by
    intro j l eq
    exact code_separates hn (nz j) (nz l) (fun i => add_left_cancel (congrFun eq i : P i+_=P i+_))
  have mem (j) : f j∈T \ S := by
    refine mem_sdiff.mpr ⟨ht j,fun h => empty _ h ⟨t j,fun i => ?_⟩⟩
    change P i+t j*codedDir j i=P i ∨ P i+t j*codedDir j i=P i+t j ∨ P i+t j*codedDir j i=P i-t j
    rcases code_signed (n := n) j i with e|e|e <;> simp [e,sub_eq_add_neg]
  have le := card_le_card_of_injOn (s := univ) f (fun j _ => mem j) inj.injOn
  rw [card_univ,code_count,card_sdiff_of_subset sub] at le
  omega

private theorem proposed_mass {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S) (i : Fin (k+2))
    (K : ℕ) (lower : ∀ a, mass S i a<K → HasUniqueFullCompletion (slice S i a)) :
    ∃ A : Finset (Board (k+2) n), Disjoint S A ∧ (∀ a, IsQueenIndep (slice (S∪A) i a)) ∧
      A.card=smallSum S i K := by
  classical
  let T (a : ZMod n) : Finset (Board (k+1) n) := if h : mass S i a<K then (lower a h).choose else slice S i a
  have inc (a) : slice S i a ⊆ T a := by
    dsimp [T]; split
    next h => exact (lower a h).choose_spec.1.1
    next => rfl
  have ind (a) : IsQueenIndep (T a) := by
    dsimp [T]; split
    next h => exact (lower a h).choose_spec.1.2.1
    next => exact slice_indep hi i a
  let A := univ.filter fun Q : Board (k+2) n => drop i Q ∈ T (Q i) \ slice S i (Q i)
  have dm (a) (q : Board (k+1) n) : drop i (plug i a q)=q := funext fun j => plug_other ..
  have eq (a) : slice A i a=T a \ slice S i a := by
    ext q; simp [A,dm]
  have union (a) : slice (S∪A) i a=T a := by
    ext q
    have e := Finset.ext_iff.mp (eq a) q
    simp only [mem_slice,mem_sdiff] at e
    simp only [mem_slice,mem_union,e]
    have imp : q ∈ slice S i a → q ∈ T a := fun h => inc a h
    simp only [mem_slice] at imp
    tauto
  refine ⟨A,Finset.disjoint_left.mpr (fun q h hA => ?_),fun a => union a ▸ ind a,?_⟩
  · exact (mem_sdiff.mp (mem_filter.mp hA).2).2 (mem_slice.mpr (by simpa using h))
  · rw [←sum_slice_card A i]
    apply sum_congr rfl
    intro a _
    rw [eq,card_sdiff_of_subset (inc a)]
    by_cases h : mass S i a<K
    · have hf := (lower a h).choose_spec.1.2.2
      simp only [T,dite_eq_left h,ite_eq_left h,hf]
      rfl
    · simp [T,h]

private theorem higher_step {K : ℕ} (hn : Odd n) (dim : 3 ≤ k+1)
    (ub₁ : M (k+1)<3*K) (ub₂ : 2^(k+1)<2*K) (gap : 2^(k+1)+(k+1)<M (k+1))
    (lower : ∀ (S : Finset (Board (k+1) n)) h,IsQueenIndep S → S.card+h=n^k → h<K → HasUniqueFullCompletion S)
    (S : Finset (Board (k+2) n)) (h : ℕ) (hi : IsQueenIndep S) (hc : S.card+h=n^(k+1))
    (ub : h ≤ M (k+1)) : HasUniqueFullCompletion S := by
  classical
  induction h generalizing S with
  | zero => exact full_unique ⟨hi,by simpa using hc⟩
  | succ h ih =>
    by_cases cover : ∀ P,∃ q∈S,Aligned q P
    · have few (i) : smallSum S i K ≤ (if h+1=M (k+1) then 1 else 0) := by
        obtain ⟨A,disj,hor,card⟩ := proposed_mass hi i K (fun a hm =>
          lower _ _ (slice_indep hi i a) (by unfold mass; have := card_le_capacity (slice_indep hi i a); omega) hm)
        rw [←card]
        by_cases nonempty : A.Nonempty
        · obtain ⟨P,pa⟩ := nonempty
          have emp (q) (qs : q∈slice S i (P i)) (al : Aligned q (drop i P)) : False := by
            have hp : drop i P∈slice (S∪A) i (P i) := mem_slice.mpr (by simp [pa])
            have hq : q∈slice (S∪A) i (P i) := mem_slice.mpr (mem_union_left _ (mem_slice.mp qs))
            have eq := hor _ hq hp al
            have sq := mem_slice.mp qs
            rw [eq,plug_drop] at sq
            exact disjoint_left.mp disj sq pa
          obtain ⟨v,hv,bv⟩ : ∃ v : Board (k+1) n,Signed v ∧ drop i P∈S.image (view i (P i) v) := by
            by_contra! miss
            have e := addable_of_missing emp miss
            rw [plug_drop] at e
            obtain ⟨q,qs,al⟩ := cover P
            exact e q qs al
          obtain ⟨eq,le⟩ := critical_pencil dim hn hi i A hor disj pa hv bv hc ub
          simpa [eq] using le
        · simp [not_nonempty_iff_eq_empty.mp nonempty]
      have box := heavy_box hi hc (by omega : h+1<3*K) few
      by_cases e : h+1=M (k+1)
      · simp [e] at box
        omega
      · simp [e] at box few
        obtain ⟨i,a,pos,small⟩ := thin_slice hi hc (Nat.succ_pos h)
        have sm : mass S i a<K := by
          have : 4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ k+1)
          omega
        have le := Finset.single_le_sum (s := univ) (f := fun b => if mass S i b<K then mass S i b else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ a)
        have eq := few i
        unfold smallSum at eq
        simp only [ite_eq_left sm,eq] at le
        omega
    · push Not at cover
      obtain ⟨P,empty⟩ := cover
      have out : P∉S := fun h => empty _ h ⟨0,fun _ => Or.inl rfl⟩
      obtain ⟨T,⟨st,ht⟩,only⟩ := ih (insert P S) (insert_indep hi empty)
        (by rw [card_insert_of_notMem out]; omega) (by omega)
      refine ⟨T,⟨(subset_insert ..).trans st,ht⟩,?_⟩
      rintro V ⟨sv,hv⟩
      apply only V ⟨Finset.insert_subset ?_ sv,hv⟩
      apply maximal_trade_gap hn sv hv empty
      have cv : V.card=n^(k+1) := hv.2
      rw [M_succ (k+1),cv]
      omega

private theorem heavy_gap (m : ℕ) (h : 3 ≤ m) : 2^m+m<M m := by
  induction m,h using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have a := twice_M m; have b := twice_M (m+1); rw [pow_succ] at b ⊢
    omega

/-- The critical-pencil endpoint starts at 13 in dimension four and gives
M_(d-1) in every dimension d ≥ 5. -/
theorem higher_completion (hn : Odd n) (n3 : 3 ≤ n) (k h : ℕ) (S : Finset (Board (k+4) n))
    (hi : IsQueenIndep S) (hc : S.card+h=n^(k+3)) (ub : h ≤ M (k+3)) : HasUniqueFullCompletion S := by
  induction k generalizing h with
  | zero =>
    exact higher_step (K := 5) hn (by decide) (by decide) (by decide) (by decide)
      (fun T t ht eq lt => four_holes n3 hn T ht eq (by omega)) S h hi hc ub
  | succ k ih =>
    apply higher_step (K := M (k+3)+1) hn (by omega) _ _ (heavy_gap _ (by omega)) _ S h hi hc ub
    · rw [M_succ (k+3)]; omega
    · have g := heavy_gap (k+3) (by omega)
      rw [pow_succ]; omega
    · intro T h ht eq lt
      exact ih h T ht eq (by omega)

end ToroidalQueens
