module
public import ToroidalQueens.OddCompletion
public import ToroidalQueens.PlanarBounds

@[expose] public section
namespace ToroidalQueens

theorem exp_completion {d n h : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) (S : Finset (Board d n))
    (hi : IsQueenIndep S) (hc : S.card+h=n^(d-1)) (small : h ≤ 2^(d-1)-1) :
    HasUniqueFullCompletion S := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, d=k+3 := ⟨d-3,by omega⟩
  change S.card+h=n^(k+2) at hc
  change h ≤ 2^(k+2)-1 at small
  have pos : 0 < 2^(k+2) := pow_pos (by decide) _
  have small' : h < 2^(k+2) := by omega
  rcases Nat.even_or_odd n with he|ho
  · have n4 : 4≤n := by obtain ⟨m,e⟩ := he; omega
    have g := even_gap_ge_threshold n4 k
    have gap : S.card+n^(k+1) ≤ n^(k+2) := by
      have b := @even_deficit n _ he (k+1)
      rw [show 2+(k+1)=k+3 by omega] at b
      exact b hi
    omega
  · exact odd_exp_completion ho (k+1) h S hi hc small'

theorem all_side_completion {d n h : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (S : Finset (Board d n))
    (hi : IsQueenIndep S) (hc : S.card+h=n^(d-1)) (small : h ≤ 2^(d-1)-2) :
    HasUniqueFullCompletion S := by
  by_cases side : n=2
  · subst n
    have := side_two_card_le_one hi
    have pow : 2 ≤ 2^(d-1) := by
      obtain ⟨k,hk⟩ : ∃k, d-1=k+1 := ⟨d-2,by omega⟩
      rw [hk,pow_succ]; have := Nat.two_pow_pos k; omega
    omega
  · exact exp_completion hd (by omega) S hi hc (by omega)

theorem side_two_sharp {d : ℕ} (hd : 3 ≤ d) :
    ∃ S : Finset (Board d 2), IsQueenIndep S ∧ S.card + (2^(d-1)-1) = 2^(d-1) ∧
      ¬ HasUniqueFullCompletion S := by
  obtain ⟨S,hs,hc⟩ := (side_two_max d).2
  have gt : 1 < 2^(d-1) := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨S,hs,by omega,?_⟩
  rintro ⟨T,⟨_,ht⟩,_⟩
  have := side_two_card_le_one ht.1
  have := ht.2
  omega

theorem forbidden_slice_bound {r d n : ℕ} (hr : 3 ≤ r) (hd : r ≤ d) (hn : 3 ≤ n)
    (forbidden : ∀ T : Finset (Board r n), ¬ IsFull T)
    (S : Finset (Board d n)) (hi : IsQueenIndep S) :
    S.card ≤ n^(d-1) - 2^(r-1)*n^(d-r) := by
  have : NeZero n := ⟨by omega⟩
  have bound (T : Finset (Board r n)) (ht : IsQueenIndep T) : T.card ≤ n^(r-1)-2^(r-1) := by
    have cap : T.card ≤ n^(r-1) := by
      cases r with
      | zero => omega
      | succ j => exact card_le_capacity ht
    by_contra! large
    obtain ⟨U,⟨_,hu⟩,_⟩ := exp_completion hr hn T ht
      (show T.card+(n^(r-1)-T.card)=n^(r-1) by omega) (by omega)
    exact forbidden U hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have b := lift_slice_bound bound k S hi
  simpa [show r+k-1=r-1+k by omega,pow_add,Nat.sub_mul] using b

end ToroidalQueens
