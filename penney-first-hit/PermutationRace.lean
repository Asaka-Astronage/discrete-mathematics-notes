import Boundary

/-! Identification of the boundary recurrence with a direct enumeration
which draws unused labels from a finite set, keeping their original values. -/
namespace Penney.Boundary

/-- Direct model: each draw chooses one of the actual unused labels. -/
def literal (a b : List Nat) : Nat → List Nat → Finset Nat → Int
  | 0, _, _ => 0
  | h+1, s, R => ∑ x ∈ R,
    let p := std (s++[x])
    if h = 0 then (if p = b then 1 else 0) - (if p = a then 1 else 0)
    else if p = a ∨ p = b then 0
    else literal a b h (s++[x]).tail! (R.erase x)

def freeSet (base : Nat) (s : List Nat) := (fresh base s).toFinset

@[simp] theorem mem_freeSet {base x : Nat} {s : List Nat} :
    x ∈ freeSet base s ↔ x < base ∧ x ∉ s := by
  simp [freeSet, fresh]

theorem std_map (f : Nat ↪o Nat) (s : List Nat) : std (s.map f) = std s := by
  unfold std
  rw [List.map_map]
  apply List.map_congr_left
  intro y hy
  simp [List.filter_map, Function.comp_def]

theorem literal_relabel (a b : List Nat) (f : Nat ↪o Nat) (h : Nat) (s : List Nat)
    (R : Finset Nat) :
    literal a b h (s.map f) (R.map f.toEmbedding) = literal a b h s R := by
  induction h generalizing s R with
  | zero => rfl
  | succ h ih =>
    simp only [literal, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x hx
    have win : s.map f ++ [f x] = (s++[x]).map f := by simp
    rw [show (f.toEmbedding x) = f x by rfl, win, std_map]
    by_cases hz : h = 0
    · simp [hz]
    by_cases hit : std (s++[x]) = a ∨ std (s++[x]) = b
    · simp [hit]
    simp only [hz, hit, ↓reduceIte]
    erw [← Finset.map_erase f.toEmbedding R x]
    have tl : ((s++[x]).map f).tail! = ((s++[x]).tail!).map f := by
      cases s <;> rfl
    rw [tl]
    exact ih _ _

/-- Order embedding that leaves a hole at the removed letter u. -/
def insertAt (u v : Nat) : Nat := if v < u then v else v+1
def deleteAt (u v : Nat) : Nat := if u < v then v-1 else v

def insertEmbedding (u : Nat) : Nat ↪o Nat :=
  OrderEmbedding.ofStrictMono (insertAt u) (by
    intro x y h
    unfold insertAt
    split_ifs <;> omega)

@[simp] theorem insert_apply (u v : Nat) : insertEmbedding u v = insertAt u v := rfl

@[simp] theorem delete_insert (u v : Nat) : deleteAt u (insertAt u v) = v := by
  unfold insertAt deleteAt
  split_ifs <;> omega

theorem insert_delete {u v : Nat} (h : v ≠ u) : insertAt u (deleteAt u v) = v := by
  unfold insertAt deleteAt
  split_ifs <;> omega

theorem insert_not_eq (u v : Nat) : insertAt u v ≠ u := by
  unfold insertAt
  split_ifs <;> omega

theorem restore (u : Nat) (s : List Nat) (hu : u ∉ s) :
    (closeGap u s).map (insertEmbedding u) = s := by
  unfold closeGap
  rw [List.map_map]
  conv_rhs => rw [← List.map_id s]
  apply List.map_congr_left
  intro v hv
  exact insert_delete (fun eq => hu (eq ▸ hv))

/-- Dropping the oldest of the old labels and closing its rank gap transports
the remaining set exactly to the set left after drawing x. -/
theorem remaining_after {base u x : Nat} {t : List Nat} (hu : u < base+1)
    (hx : x ∈ freeSet (base+1) (u::t)) (hnt : u ∉ t) :
    (freeSet base (closeGap u (t++[x]))).map (insertEmbedding u).toEmbedding =
    (freeSet (base+1) (u::t)).erase x := by
  have hux : u ∉ t++[x] := by
    have := (mem_freeSet.mp hx).2
    simp_all [ne_comm]
  have restored := restore u (t++[x]) hux
  have mem : ∀ y, insertAt u y ∈ t++[x] ↔ y ∈ closeGap u (t++[x]) := by
    intro y
    conv_lhs => rw [← restored]
    exact List.mem_map_of_injective (insertEmbedding u).injective
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨yb, yn⟩ := mem_freeSet.mp hy
    have hnot := (mem y).not.mpr yn
    simp only [List.mem_append, List.mem_singleton, not_or] at hnot
    apply Finset.mem_erase.mpr
    refine ⟨hnot.2, mem_freeSet.mpr ⟨?_, ?_⟩⟩
    · change insertAt u y < base+1
      unfold insertAt
      split_ifs <;> omega
    · change insertAt u y ∉ u::t
      simp [insert_not_eq, hnot.1]
  · intro hz
    obtain ⟨znx, hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨zb, zn⟩ := mem_freeSet.mp hz
    simp only [List.mem_cons, not_or] at zn
    refine Finset.mem_map.mpr ⟨deleteAt u z, mem_freeSet.mpr ⟨?_, ?_⟩,
      insert_delete zn.1⟩
    · unfold deleteAt
      split_ifs <;> omega
    · apply (mem (deleteAt u z)).not.mp
      rw [insert_delete zn.1]
      simp [zn.2, znx]

/-- Exact semantic equivalence: the direct model neither drops ranks nor looks
at a certificate. It enumerates every possible next draw explicitly. -/
theorem count_literal (a b : List Nat) {l : Nat} (hl : 0 < l) (h : Nat)
    (s : List Nat) (hs : live (l+h) l s) :
    count a b l h s = literal a b h s (freeSet (l+h) s) := by
  induction h generalizing s with
  | zero => simp [count, table, literal]
  | succ h ih =>
    rw [count_succ _ _ hs, literal]
    have hn : (fresh (l+h+1) s).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.sum_toFinset _ hn]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x ∈ fresh (l+h+1) s := List.mem_toFinset.mp hx
    unfold term
    by_cases h₀ : h = 0
    · simp [h₀]
    by_cases hit : std (s++[x]) = a ∨ std (s++[x]) = b
    · simp [hit]
    simp only [h₀, hit, ↓reduceIte]
    rw [ih _ (live_update hl hs hx')]
    cases s with
    | nil =>
      simp [live] at hs
      omega
    | cons u t =>
      have notin : u ∉ t++[x] := by
        have hnot := (List.nodup_cons.mp hs.2.1).1
        have hxnot := (mem_freeSet.mp hx).2
        simp_all [ne_comm]
      have U := literal_relabel a b (insertEmbedding u) h (update (u::t) x)
        (freeSet (l+h) (update (u::t) x))
      simp only [update, List.cons_append, List.head!_cons, List.tail!_cons] at U ⊢
      erw [restore _ _ notin, remaining_after (base := l+h) (hs.2.2 u (by simp)) hx
        (List.nodup_cons.mp hs.2.1).1] at U
      exact U.symm

/-- Each ordered choice of an initial boundary is generated just once. -/
theorem words_nodup (alphabet l : Nat) : (words alphabet l).Nodup := by
  induction l with
  | zero => simp [words]
  | succ l ih =>
    rw [words, List.nodup_flatMap]
    constructor
    · intro s _
      exact (List.nodup_range.filter _).map (by intro a b eq; simpa using eq)
    · apply ih.imp
      intro u v huv z zu zv
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp zu
      obtain ⟨w, _, eq⟩ := List.mem_map.mp zv
      exact huv (List.cons.inj eq).2.symm

/-- Fix the first k-1 labels, then enumerate all permutations of the remaining
labels by drawing each next value from the unused set. The score is +1 for a
first hit on B at the last draw, -1 for a first hit on A there, and 0 otherwise. -/
def permutationDifference (k n : Nat) (a : List Nat) : Int :=
  ∑ s ∈ (words n (k-1)).toFinset,
    literal a (rotateRight a) (n-(k-1)) s (freeSet n s)

theorem small_permutations {k n : Nat} (hk : k = 3 ∨ k = 4) (hn : k < n)
    {a : List Nat} (hlen : a.length = k) (hd : a.Nodup) (hr : ∀ x ∈ a, x < k) :
    0 < permutationDifference k n a := by
  let h := n-(k-1)
  have H : 2 ≤ h := by dsimp [h]; omega
  have e : k-1+h = n := by dsimp [h]; omega
  have P := all_small_horizons hk H hlen hd hr
  change 0 < ((words (k-1+h) (k-1)).map (count a (rotateRight a) (k-1) h)).sum at P
  rw [← List.sum_toFinset _ (words_nodup _ _)] at P
  unfold permutationDifference
  change 0 < ∑ s ∈ (words n (k-1)).toFinset, literal a (rotateRight a) h s (freeSet n s)
  rw [← e]
  convert P using 1
  apply Finset.sum_congr rfl
  intro s hs
  exact (count_literal _ _ (by omega) h s (mem_words.mp (List.mem_toFinset.mp hs))).symm

end Penney.Boundary

#print axioms Penney.Boundary.small_permutations
