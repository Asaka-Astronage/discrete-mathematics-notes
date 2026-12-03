import Mathlib

/-! Exact boundary certificates for eight further letters of the race.
Ranks are zero-based. No certificate data are imported from another program. -/
namespace Penney.Boundary

def words (alphabet : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | l + 1 => (words alphabet l).flatMap fun s =>
      ((List.range alphabet).filter fun x => !(s.contains x)).map fun x => x :: s

theorem mem_words {alphabet l : Nat} {s : List Nat} :
    s ∈ words alphabet l ↔ s.length = l ∧ s.Nodup ∧ ∀ x ∈ s, x < alphabet := by
  induction l generalizing s with
  | zero =>
    cases s <;> simp [words]
  | succ l ih =>
    cases s with
    | nil => simp [words]
    | cons x xs =>
      simp [words, ih, List.nodup_cons, and_assoc, and_left_comm, and_comm]

def std (s : List Nat) := s.map fun x => (s.filter (· < x)).length

def rotateRight (a : List Nat) := a.getLast?.toList ++ a.dropLast

def closeGap (old : Nat) (xs : List Nat) : List Nat :=
  xs.map fun v => if old < v then v - 1 else v

/-- Base-b encode/decode of a fixed-length state, least significant digit first. -/
def address (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + b * address b xs

def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | l+1, i => i % b :: digits b l (i/b)

theorem digits_address {b : Nat} (hb : 0 < b) (s : List Nat) (hr : ∀ x ∈ s, x < b) :
    digits b s.length (address b s) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := hr x (by simp)
    simp [digits, address, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt hx, ih (fun y hy => hr y (by simp [hy]))]

theorem address_lt {b : Nat} (s : List Nat) (hr : ∀ x ∈ s, x < b) :
    address b s < b^s.length := by
  induction s with
  | nil => simp [address]
  | cons x xs ih =>
    have hx := hr x (by simp)
    have hi := ih (fun y hy => hr y (by simp [hy]))
    have M := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
    simp only [address, List.length_cons, pow_succ]
    nlinarith only [hx, M]

def live (base l : Nat) (s : List Nat) : Prop :=
  s.length = l ∧ s.Nodup ∧ ∀ x ∈ s, x < base

def fresh (base : Nat) (s : List Nat) := (List.range base).filter fun x => !(s.contains x)

def update (s : List Nat) (x : Nat) := closeGap s.head! (s ++ [x]).tail!

def term (a b s : List Nat) (h x : Nat) (previous : List Nat → Int) : Int :=
  let p := std (s ++ [x])
  if h = 0 then (if p = b then 1 else 0) - (if p = a then 1 else 0)
  else if p = a ∨ p = b then 0 else previous (update s x)

def table (a b : List Nat) (l : Nat) : Nat → Array Int
  | 0 => #[]
  | h+1 =>
    let prev := table a b l h
    let base := l+h+1
    Array.ofFn fun (i : Fin (base^l)) =>
      let s := digits base l i
      ((fresh base s).map fun x => term a b s h x
        (fun t => prev[address (l+h) t]?.getD 0)).sum

def count (a b : List Nat) (l h : Nat) (s : List Nat) : Int :=
  (table a b l h)[address (l+h) s]?.getD 0

/-- Each entry of the memoized array has the stated counting recurrence. -/
theorem count_succ (a b : List Nat) {l h : Nat} {s : List Nat}
    (hs : live (l+h+1) l s) :
    count a b l (h+1) s = ((fresh (l+h+1) s).map fun x =>
      term a b s h x (count a b l h)).sum := by
  have hi := address_lt s hs.2.2
  rw [hs.1] at hi
  have hd := digits_address (by omega : 0 < l+h+1) s hs.2.2
  rw [hs.1] at hd
  simp [count, table, ← Nat.add_assoc l h 1, hi, hd]
  rfl

/-- All states reached by a legal draw still have the correct alphabet and no repeats. -/
theorem live_update {l h : Nat} (hl : 0 < l) {s : List Nat}
    (hs : live (l+h+1) l s) {x : Nat} (hx : x ∈ fresh (l+h+1) s) :
    live (l+h) l (update s x) := by
  simp [fresh] at hx
  rcases s with _ | ⟨u, t⟩
  · simp [live] at hs
    omega
  rcases hs with ⟨hlen, hn, hr⟩
  have hn' : (t ++ [x]).Nodup := by
    rw [List.nodup_append_comm]
    simp_all
  have exclusion : ∀ y ∈ t ++ [x], y ≠ u := by
    intro y hy
    simp at hy
    rcases hy with hy | rfl
    · exact fun eq => List.nodup_cons.mp hn |>.1 (eq ▸ hy)
    · exact fun eq => hx.2 (by simp [eq])
  have bounded : ∀ y ∈ t ++ [x], y < l+h+1 := by
    intro y hy
    simp at hy
    rcases hy with hy | rfl
    · exact hr y (by simp [hy])
    · exact Nat.lt_succ_of_le hx.1
  have hu := hr u (by simp)
  simp only [update, List.cons_append, List.head!_cons, List.tail!_cons, closeGap, live,
    List.length_map, List.length_append, List.length_singleton]
  refine ⟨by simpa using hlen, ?_, ?_⟩
  · apply (List.nodup_map_iff_inj_on hn').mpr
    intro i hi j hj eq
    have h₁ := exclusion i hi
    have h₂ := exclusion j hj
    change (if u < i then i-1 else i) = (if u < j then j-1 else j) at eq
    split_ifs at eq <;> omega
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    have az := bounded z hz
    have uz := exclusion z hz
    change (if u < z then z-1 else z) < l+h
    split_ifs <;> omega

/-- Two monotone boundary states that can be extended backwards indefinitely. -/
def anchor (k h : Nat) (down : Bool) : List Nat :=
  if down then ((List.range (k-1)).reverse.map fun i => h+i) else List.range (k-1)

def monotonePattern (k : Nat) (down : Bool) :=
  if down then (List.range k).reverse else List.range k

def anchorDraw (k h : Nat) (down : Bool) := if down then h else k-1

theorem anchor_edge {k : Nat} (hk : k = 3 ∨ k = 4) (h : Nat) (down : Bool) :
    let l := k-1
    let s := anchor k (h+1) down
    let x := anchorDraw k h down
    live (l+h+1) l s ∧ x ∈ fresh (l+h+1) s ∧
    std (s++[x]) = monotonePattern k down ∧ update s x = anchor k h down := by
  rcases hk with rfl | rfl <;> cases down <;>
    simp [anchor, anchorDraw, monotonePattern, live, fresh, std, update, closeGap,
      List.range_succ, Nat.add_comm, Nat.add_left_comm] <;> omega

def raceDifference (k h : Nat) (a : List Nat) : Int :=
  let l := k-1
  let t := table a (rotateRight a) l h
  ((words (l+h) l).map fun s => t[address (l+h) s]?.getD 0).sum

/-- Base, short horizons, and a strictly positive state on a safe monotone path. -/
def certificate (k : Nat) (a : List Nat) : Bool :=
  let l := k-1
  let b := rotateRight a
  let t := table a b l 8
  let val := fun s => t[address (l+8) s]?.getD 0
  let states := words (l+8) l
  (states.all fun s => 0 ≤ val s) &&
    ([false, true].any fun down =>
      monotonePattern k down != a && monotonePattern k down != b &&
      0 < val (anchor k 8 down)) &&
    ((List.range 7).all fun i => 0 < raceDifference k (i+2) a)

theorem checked_three : (words 3 3).all (certificate 3) = true := by native_decide
theorem checked_four : (words 4 4).all (certificate 4) = true := by native_decide

theorem small_patterns {k : Nat} (hk : k = 3 ∨ k = 4)
    {a : List Nat} (hlen : a.length = k) (hd : a.Nodup) (hr : ∀ x ∈ a, x < k) :
    certificate k a = true := by
  have mem : a ∈ words k k := mem_words.mpr ⟨hlen, hd, hr⟩
  rcases hk with rfl | rfl
  · exact List.all_eq_true.mp checked_three a mem
  · exact List.all_eq_true.mp checked_four a mem

theorem unpack {k : Nat} {a : List Nat} (cert : certificate k a = true) :
    (∀ s, live (k-1+8) (k-1) s → 0 ≤ count a (rotateRight a) (k-1) 8 s) ∧
    (∃ d, monotonePattern k d ≠ a ∧ monotonePattern k d ≠ rotateRight a ∧
      0 < count a (rotateRight a) (k-1) 8 (anchor k 8 d)) ∧
    (∀ i < 7, 0 < raceDifference k (i+2) a) := by
  simp only [certificate, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, bne_iff_ne, List.mem_range] at cert
  refine ⟨fun s hs => cert.1.1 s (mem_words.mpr hs), ?_, cert.2⟩
  obtain ⟨d, _, ⟨h₁, h₂⟩, h₃⟩ := cert.1.2
  exact ⟨d, h₁, h₂, h₃⟩

theorem term_nonneg {a b s : List Nat} {l h x : Nat} (hpos : 0 < h)
    (hl : 0 < l) (hs : live (l+h+1) l s) (hx : x ∈ fresh (l+h+1) s)
    (ih : ∀ t, live (l+h) l t → 0 ≤ count a b l h t) :
    0 ≤ term a b s h x (count a b l h) := by
  unfold term
  simp only [ite_eq_right (Nat.ne_of_gt hpos)]
  split
  · exact le_rfl
  · exact ih _ (live_update hl hs hx)

theorem counts_nonneg {a : List Nat} {k : Nat} (hk : k = 3 ∨ k = 4)
    (cert : certificate k a = true) {h : Nat} (hh : 8 ≤ h) :
    ∀ s, live (k-1+h) (k-1) s → 0 ≤ count a (rotateRight a) (k-1) h s := by
  induction h, hh using Nat.le_induction with
  | base => exact (unpack cert).1
  | succ h hh ih =>
    intro s hs
    rw [count_succ _ _ hs]
    apply List.sum_nonneg
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact term_nonneg (by omega) (by omega) hs hx ih

theorem term_le_sum {α : Type*} {xs : List α} {f : α → Int}
    (nn : ∀ z ∈ xs, 0 ≤ f z) (z : α) (hz : z ∈ xs) : f z ≤ (xs.map f).sum := by
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact nn v hv

theorem anchor_positive {a : List Nat} {k : Nat} (hk : k = 3 ∨ k = 4)
    (cert : certificate k a = true) {d : Bool}
    (na : monotonePattern k d ≠ a) (nb : monotonePattern k d ≠ rotateRight a)
    (base : 0 < count a (rotateRight a) (k-1) 8 (anchor k 8 d))
    {h : Nat} (hh : 8 ≤ h) : 0 < count a (rotateRight a) (k-1) h (anchor k h d) := by
  induction h, hh using Nat.le_induction with
  | base => exact base
  | succ h hh ih =>
    obtain ⟨hs, hx, window, moved⟩ := anchor_edge hk h d
    rw [count_succ _ _ hs]
    let s := anchor k (h+1) d
    let f := fun x => term a (rotateRight a) s h x (count a (rotateRight a) (k-1) h)
    have allnn : ∀ x ∈ fresh (k-1+h+1) s, 0 ≤ f x :=
      fun x hx' => term_nonneg (by omega) (by omega) hs hx' (counts_nonneg hk cert hh)
    have good : 0 < f (anchorDraw k h d) := by
      simpa [f, s, term, show h ≠ 0 by omega, window, na, nb, moved] using ih
    exact good.trans_le (term_le_sum allnn _ hx)

/-- Positivity for every horizon for patterns of length three and four.
The length of the full permutation in this statement is (k-1)+h. -/
theorem all_small_horizons {k h : Nat} (hk : k = 3 ∨ k = 4) (hh : 2 ≤ h)
    {a : List Nat} (hlen : a.length = k) (hd : a.Nodup) (hr : ∀ x ∈ a, x < k) :
    0 < raceDifference k h a := by
  have cert := small_patterns hk hlen hd hr
  by_cases long : 8 ≤ h
  · obtain ⟨d, ha, hb, pos⟩ := (unpack cert).2.1
    have pos' := anchor_positive hk cert ha hb pos long
    have member : anchor k h d ∈ words (k-1+h) (k-1) := by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
      exact mem_words.mpr (anchor_edge hk v d).1
    change 0 < ((words (k-1+h) (k-1)).map (count a (rotateRight a) (k-1) h)).sum
    exact pos'.trans_le (term_le_sum
      (fun x hx => counts_nonneg hk cert long x (mem_words.mp hx)) _ member)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hh
    rw [show h = i+2 by omega]
    exact (unpack cert).2.2 i (by omega)

/-- The number of private elements in gap j of the common chain. -/
def gapCount (common privatePart : List Nat) (j : Nat) : Nat :=
  (privatePart.filter fun x => (common.filter (· < x)).length == j).length

def overlap (k d : Nat) (u v : List Nat) : Nat :=
  let s := u.drop d
  let t := v.take (k-d)
  if std s != std t then 0 else
    ((List.range (k-d+1)).map fun j =>
      let a := gapCount s (u.take d) j
      let b := gapCount t (v.drop (k-d)) j
      (a+b).choose a).prod

/-- The bracket on the right of (1), before any uniform majorization. -/
def localMargin (k : Nat) (a : List Nat) : ℚ :=
  let b := rotateRight a
  let M := fun d v => overlap k d a v + overlap k d b v
  let leading := (M 1 a : ℚ) - M 1 b
  let S := ((List.range (k-2)).map fun i =>
    let d := i+2
    ((k+1).factorial : ℚ) * M d b / (k+d).factorial).sum
  let e := 2*((k:ℚ)+1)/k.factorial
  let θ := 1 - 3*((k:ℚ)-1)/k.factorial
  leading - (S+e)/θ

theorem overlap_five : (words 5 5).all (fun a => 0 < localMargin 5 a) = true := by
  native_decide
theorem overlap_six : (words 6 6).all (fun a => 0 < localMargin 6 a) = true := by
  native_decide

theorem local_margin_positive {k : Nat} (hk : k = 5 ∨ k = 6)
    {a : List Nat} (hlen : a.length = k) (hd : a.Nodup) (hr : ∀ x ∈ a, x < k) :
    0 < localMargin k a := by
  have mem : a ∈ words k k := mem_words.mpr ⟨hlen, hd, hr⟩
  rcases hk with rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp overlap_five a mem)
  · exact of_decide_eq_true (List.all_eq_true.mp overlap_six a mem)

end Penney.Boundary
