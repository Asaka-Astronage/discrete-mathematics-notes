module
public import ToroidalQueens.Slices

@[expose] public section
namespace ToroidalQueens
variable {k n : ℕ} [NeZero n]

noncomputable def mass (S : Finset (Board (k+2) n)) (i : Fin (k+2)) (a : ZMod n) : ℕ :=
  n^k - (slice S i a).card

theorem mass_sum {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S) (i) :
    ∑ a, mass S i a = n^(k+1)-S.card := by
  simp only [mass]
  rw [Finset.sum_tsub_distrib _ (fun a _ => card_le_capacity (slice_indep hi i a)),
    sum_slice_card]
  simp [ZMod.card,pow_succ,Nat.mul_comm]

theorem full_axis_hits {S : Finset (Board (k+1) n)} (hi : IsQueenIndep S)
    (hc : S.card = n^k) (j : Fin (k+1)) (p : Board (k+1) n) :
    ∃ q ∈ S, ∀ i, i ≠ j → q i = p i := by
  classical
  have e : S.image (drop j) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr (drop_injOn hi j),hc]
    simp [Board,ZMod.card]
  obtain ⟨q,hq,h⟩ := Finset.mem_image.mp (show drop j p ∈ S.image (drop j) by simp [e])
  refine ⟨q,hq,?_⟩
  intro i ne
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne
  exact congrFun h l

private theorem positive_of_missing {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S)
    (j : Fin (k+2)) {p : Board (k+1) n} (hp : p ∉ S.image (drop j)) (l : Fin (k+1)) :
    0 < mass S (j.succAbove l) (p l) := by
  classical
  let i := j.succAbove l
  let P := plug j 0 p
  have e : P i = p l := plug_other ..
  have ne : i ≠ j := Fin.succAbove_ne j l
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq ne.symm
  by_contra! h
  have full : (slice S i (p l)).card = n^k := by
    have := card_le_capacity (slice_indep hi i (p l))
    change n^k - (slice S i (p l)).card ≤ 0 at h
    omega
  obtain ⟨q,hq,h⟩ := full_axis_hits (slice_indep hi i (p l)) full b (drop i P)
  apply hp
  refine Finset.mem_image.mpr ⟨_,mem_slice.mp hq,?_⟩
  funext a
  change plug i (p l) q (j.succAbove a) = p a
  by_cases eq : j.succAbove a=i
  · rw [eq,plug_at,←e,←eq]
    exact plug_other ..
  · obtain ⟨c,hc⟩ := Fin.exists_succAbove_eq eq
    have cb : c ≠ b := by rintro rfl; exact Fin.succAbove_ne j a (hc.symm.trans hb)
    rw [←hc,plug_other,h c cb]
    change P (i.succAbove c) = p a
    rw [hc]
    exact plug_other ..

/-- A one-hole slice, or a positive slice of at most half the global deficit. -/
theorem thin_slice {S : Finset (Board (k+2) n)} (hi : IsQueenIndep S) {h}
    (hc : S.card+h=n^(k+1)) (pos : 0<h) :
    ∃ i a, 0 < mass S i a ∧ (mass S i a = 1 ∨ 2*mass S i a ≤ h) := by
  classical
  have total (i) : ∑ a, mass S i a = h := by rw [mass_sum hi]; omega
  by_cases one : h=1
  · obtain ⟨a,_,ha⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ a, mass S 0 a by rw [total]; omega)
    have ub := Finset.single_le_sum (f := mass S 0) (fun x _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [total] at ub
    exact ⟨0,a,ha,Or.inl (by omega)⟩
  let j : Fin (k+2) := 0
  let holes := (S.image (drop j))ᶜ
  have cnt : holes.card = h := by
    simp only [holes,Finset.card_compl,Finset.card_image_iff.mpr (drop_injOn hi j)]
    simp [Board,ZMod.card]; omega
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (show 1 < holes.card by omega)
  obtain ⟨l,hl⟩ : ∃ l, p l ≠ q l := by simpa [funext_iff] using ne
  let i := j.succAbove l
  have a := positive_of_missing hi j (Finset.mem_compl.mp hp) l
  have b := positive_of_missing hi j (Finset.mem_compl.mp hq) l
  have both := Finset.sum_le_sum_of_subset (f := mass S i)
    (Finset.subset_univ ({p l,q l} : Finset (ZMod n)))
  rw [Finset.sum_pair hl,total] at both
  change 0 < mass S i (p l) at a
  change 0 < mass S i (q l) at b
  by_cases small : 2*mass S i (p l) ≤ h
  · exact ⟨i,p l,a,Or.inr small⟩
  · exact ⟨i,q l,b,Or.inr (by omega)⟩

end ToroidalQueens
