module
public import ToroidalQueens.PlanarBounds

@[expose] public section
namespace ToroidalQueens

/-- Four times the centered coordinate. This uses no division in the coefficient ring. -/
def center4 {R : Type*} [CommRing R] (x : Fin 4 → R) (i : Fin 4) : R :=
  4*x i-(x 0+x 1+x 2+x 3)

def QuarterSquare {R : Type*} [CommRing R] (x y : Fin 4 → R) : Prop :=
  ∃ r : Fin 4 → Fin 4,
    (∀ i, i ≠ r i ∧ i ≠ r (r i) ∧ i ≠ r (r (r i)) ∧ r i ≠ r (r i) ∧
      r i ≠ r (r (r i)) ∧ r (r i) ≠ r (r (r i))) ∧
    ∀ i, center4 x (r i) = -center4 y i ∧ center4 y (r i) = center4 x i

private def permTable : Fin 9 → Fin 4 → Fin 4 := ![![1,0,3,2],![1,2,3,0],![1,3,0,2],![2,0,3,1],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,2,0,1],![3,2,1,0]]
set_option synthInstance.maxSize 100000 in
set_option maxSynthPendingDepth 10000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem enumerateDerangements :
    ∀ f : Fin 4 → Fin 4, (∀ i j, f i=f j → i=j) → (∀ i, f i≠i) →
      ∃ a : Fin 9, ∀ i, f i=permTable a i := by decide +kernel

private def feasible (a b c : Fin 9) : Prop := ∀ i,
  permTable a i ≠ permTable b i ∧ permTable a i ≠ permTable c i ∧ permTable b i ≠ permTable c i

set_option synthInstance.maxSize 100000 in
set_option maxSynthPendingDepth 10000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem enumerateTriples : ∀ a b c : Fin 9, feasible a b c →
  (a,b,c)=(0,4,8) ∨
  (a,b,c)=(0,5,7) ∨
  (a,b,c)=(0,7,5) ∨
  (a,b,c)=(0,8,4) ∨
  (a,b,c)=(1,4,6) ∨
  (a,b,c)=(1,6,4) ∨
  (a,b,c)=(2,3,8) ∨
  (a,b,c)=(2,8,3) ∨
  (a,b,c)=(3,2,8) ∨
  (a,b,c)=(3,8,2) ∨
  (a,b,c)=(4,0,8) ∨
  (a,b,c)=(4,1,6) ∨
  (a,b,c)=(4,6,1) ∨
  (a,b,c)=(4,8,0) ∨
  (a,b,c)=(5,0,7) ∨
  (a,b,c)=(5,7,0) ∨
  (a,b,c)=(6,1,4) ∨
  (a,b,c)=(6,4,1) ∨
  (a,b,c)=(7,0,5) ∨
  (a,b,c)=(7,5,0) ∨
  (a,b,c)=(8,0,4) ∨
  (a,b,c)=(8,2,3) ∨
  (a,b,c)=(8,3,2) ∨
  (a,b,c)=(8,4,0) := by
  let table : List (Fin 9 × Fin 9 × Fin 9) := [(0,4,8),(0,5,7),(0,7,5),(0,8,4),(1,4,6),(1,6,4),(2,3,8),(2,8,3),(3,2,8),(3,8,2),(4,0,8),(4,1,6),(4,6,1),(4,8,0),(5,0,7),(5,7,0),(6,1,4),(6,4,1),(7,0,5),(7,5,0),(8,0,4),(8,2,3),(8,3,2),(8,4,0)]
  have checked : ∀ a b c : Fin 9, feasible a b c → (a,b,c) ∈ table := by
    unfold feasible
    dsimp only [table]
    decide +kernel
  intro a b c good
  simpa only [table,List.mem_cons,List.not_mem_nil,or_false] using checked a b c good

/- Index both sides by the same abscissae. The three permutations match ordinates,
sums, and differences from the second side to the first. -/
set_option synthInstance.maxSize 100000 in
set_option maxSynthPendingDepth 10000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem quarter_turn_trade {n : ℕ} (hn : Nat.Coprime n 6)
    (x y : Fin 4 → ZMod n) (hx : Function.Injective x)
    (a b c : Equiv.Perm (Fin 4))
    (distinct : ∀ i, a i≠i ∧ b i≠i ∧ c i≠i ∧ a i≠b i ∧ a i≠c i ∧ b i≠c i)
    (plus : ∀ i, x i+y (a i)=x (b i)+y (b i))
    (minus : ∀ i, x i-y (a i)=x (c i)-y (c i)) : QuarterSquare x y := by
  obtain ⟨A,hA⟩ := enumerateDerangements a (fun _ _ e => a.injective e) (fun i => (distinct i).1)
  obtain ⟨B,hB⟩ := enumerateDerangements b (fun _ _ e => b.injective e) (fun i => (distinct i).2.1)
  obtain ⟨C,hC⟩ := enumerateDerangements c (fun _ _ e => c.injective e) (fun i => (distinct i).2.2.1)
  have good : feasible A B C := fun i => by
    simpa only [←hA,←hB,←hC] using (distinct i).2.2.2
  have cancel2 (u v : ZMod n) (h : 2*u=2*v) : u=v := by
    have hd : Nat.Coprime 2 n := (hn.symm.pow_left 3).of_dvd_left (by decide : 2 ∣ 6^3)
    exact (ZMod.isUnit_iff_coprime 2 n |>.mpr hd).mul_right_inj.mp h
  have cancel3 (u v : ZMod n) (h : 3*u=3*v) : u=v := by
    have hd : Nat.Coprime 3 n := (hn.symm.pow_left 3).of_dvd_left (by decide : 3 ∣ 6^3)
    exact (ZMod.isUnit_iff_coprime 3 n |>.mpr hd).mul_right_inj.mp h
  have cancel4 (u v : ZMod n) (h : 4*u=4*v) : u=v := by
    have hd : Nat.Coprime 4 n := (hn.symm.pow_left 3).of_dvd_left (by decide : 4 ∣ 6^3)
    exact (ZMod.isUnit_iff_coprime 4 n |>.mpr hd).mul_right_inj.mp h
  rcases enumerateTriples A B C good with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel2
    linear_combination (-1)*h1 + (1)*h2 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![2,3,1,0], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 2 = -center4 y 0
      unfold center4
      linear_combination (-1)*h0 + (1)*h2 + (-2)*h3
    · change center4 y 2 = center4 x 0
      unfold center4
      linear_combination (-2)*h0 + (-1)*h1 + (1)*h3
    · change center4 x 3 = -center4 y 1
      unfold center4
      linear_combination (1)*h0 + (-2)*h1 + (-1)*h2
    · change center4 y 3 = center4 x 1
      unfold center4
      linear_combination (1)*h1 + (-2)*h2 + (-1)*h3
    · change center4 x 1 = -center4 y 2
      unfold center4
      linear_combination (-1)*h0 + (1)*h2 + (2)*h3
    · change center4 y 1 = center4 x 2
      unfold center4
      linear_combination (2)*h0 + (-1)*h1 + (1)*h3
    · change center4 x 0 = -center4 y 3
      unfold center4
      linear_combination (1)*h0 + (2)*h1 + (-1)*h2
    · change center4 y 0 = center4 x 3
      unfold center4
      linear_combination (1)*h1 + (2)*h2 + (-1)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![3,2,0,1], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 3 = -center4 y 0
      unfold center4
      linear_combination (-1)*h0 + (1)*h2 + (-2)*h3
    · change center4 y 3 = center4 x 0
      unfold center4
      linear_combination (-2)*h0 + (-1)*h1 + (1)*h3
    · change center4 x 2 = -center4 y 1
      unfold center4
      linear_combination (1)*h0 + (-2)*h1 + (-1)*h2
    · change center4 y 2 = center4 x 1
      unfold center4
      linear_combination (1)*h1 + (-2)*h2 + (-1)*h3
    · change center4 x 0 = -center4 y 2
      unfold center4
      linear_combination (1)*h0 + (2)*h1 + (-1)*h2
    · change center4 y 0 = center4 x 2
      unfold center4
      linear_combination (1)*h1 + (2)*h2 + (-1)*h3
    · change center4 x 1 = -center4 y 3
      unfold center4
      linear_combination (-1)*h0 + (1)*h2 + (2)*h3
    · change center4 y 1 = center4 x 3
      unfold center4
      linear_combination (2)*h0 + (-1)*h1 + (1)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel2
    linear_combination (-1)*h0 + (1)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h1 + (1)*h2 + (1)*h3 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (1)*h2 + (1)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h1 + (2)*h2 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (2)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (-1)*h1 + (1)*h2 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (-1)*h1 + (1)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel4
    linear_combination (-1)*h0 + (-1)*h1 + (2)*h2 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![1,2,3,0], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 1 = -center4 y 0
      unfold center4
      linear_combination (1)*h0 + (1)*h1 + (1)*h2 + (3)*h3
    · change center4 y 1 = center4 x 0
      unfold center4
      linear_combination (-3)*h0 + (-1)*h1 + (-1)*h2 + (-1)*h3
    · change center4 x 2 = -center4 y 1
      unfold center4
      linear_combination (-3)*h0 + (1)*h1 + (-3)*h2 + (-1)*h3
    · change center4 y 2 = center4 x 1
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (-1)*h2 + (-1)*h3
    · change center4 x 3 = -center4 y 2
      unfold center4
      linear_combination (1)*h0 + (-3)*h1 + (1)*h2 + (-1)*h3
    · change center4 y 3 = center4 x 2
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (3)*h2 + (-1)*h3
    · change center4 x 0 = -center4 y 3
      unfold center4
      linear_combination (1)*h0 + (1)*h1 + (1)*h2 + (-1)*h3
    · change center4 y 0 = center4 x 3
      unfold center4
      linear_combination (1)*h0 + (3)*h1 + (-1)*h2 + (3)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![3,0,1,2], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 3 = -center4 y 0
      unfold center4
      linear_combination (-3)*h0 + (-1)*h1 + (-3)*h2 + (1)*h3
    · change center4 y 3 = center4 x 0
      unfold center4
      linear_combination (-1)*h0 + (-1)*h1 + (1)*h2 + (-1)*h3
    · change center4 x 0 = -center4 y 1
      unfold center4
      linear_combination (1)*h0 + (3)*h1 + (1)*h2 + (1)*h3
    · change center4 y 0 = center4 x 1
      unfold center4
      linear_combination (-1)*h0 + (-1)*h1 + (-3)*h2 + (-1)*h3
    · change center4 x 1 = -center4 y 2
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (1)*h2 + (1)*h3
    · change center4 y 1 = center4 x 2
      unfold center4
      linear_combination (-1)*h0 + (3)*h1 + (1)*h2 + (3)*h3
    · change center4 x 2 = -center4 y 3
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (1)*h2 + (-3)*h3
    · change center4 y 2 = center4 x 3
      unfold center4
      linear_combination (3)*h0 + (-1)*h1 + (1)*h2 + (-1)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel4
    linear_combination (-1)*h0 + (-1)*h1 + (2)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (1)*h2 + (1)*h3 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 3=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h1 + (1)*h2 + (1)*h3 + (1)*h4
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-2)*h0 + (1)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 2=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-2)*h1 + (1)*h2 + (1)*h4 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (-1)*h1 + (1)*h2 + (-1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 0=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 1=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel3
    linear_combination (-1)*h0 + (-1)*h1 + (1)*h3 + (-1)*h4
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel4
    linear_combination (-2)*h0 + (1)*h2 + (1)*h3 + (-1)*h4 + (1)*h5
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 1+y 1 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 2-y 2 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 2+y 2 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 1-y 1 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![1,3,0,2], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 1 = -center4 y 0
      unfold center4
      linear_combination (1)*h0 + (1)*h1 + (1)*h2 + (3)*h3
    · change center4 y 1 = center4 x 0
      unfold center4
      linear_combination (-3)*h0 + (-1)*h1 + (-1)*h2 + (-1)*h3
    · change center4 x 3 = -center4 y 1
      unfold center4
      linear_combination (-3)*h0 + (1)*h1 + (-3)*h2 + (-1)*h3
    · change center4 y 3 = center4 x 1
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (-1)*h2 + (-1)*h3
    · change center4 x 0 = -center4 y 2
      unfold center4
      linear_combination (1)*h0 + (1)*h1 + (1)*h2 + (-1)*h3
    · change center4 y 0 = center4 x 2
      unfold center4
      linear_combination (1)*h0 + (3)*h1 + (-1)*h2 + (3)*h3
    · change center4 x 2 = -center4 y 3
      unfold center4
      linear_combination (1)*h0 + (-3)*h1 + (1)*h2 + (-1)*h3
    · change center4 y 2 = center4 x 3
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (3)*h2 + (-1)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 0+y 0 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 3-y 3 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 3+y 3 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 0-y 0 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    refine ⟨![2,0,3,1], by decide, ?_⟩
    intro i
    fin_cases i <;> constructor
    · change center4 x 2 = -center4 y 0
      unfold center4
      linear_combination (-3)*h0 + (-1)*h1 + (-3)*h2 + (1)*h3
    · change center4 y 2 = center4 x 0
      unfold center4
      linear_combination (-1)*h0 + (-1)*h1 + (1)*h2 + (-1)*h3
    · change center4 x 0 = -center4 y 1
      unfold center4
      linear_combination (1)*h0 + (3)*h1 + (1)*h2 + (1)*h3
    · change center4 y 0 = center4 x 1
      unfold center4
      linear_combination (-1)*h0 + (-1)*h1 + (-3)*h2 + (-1)*h3
    · change center4 x 3 = -center4 y 2
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (1)*h2 + (-3)*h3
    · change center4 y 3 = center4 x 2
      unfold center4
      linear_combination (3)*h0 + (-1)*h1 + (1)*h2 + (-1)*h3
    · change center4 x 1 = -center4 y 3
      unfold center4
      linear_combination (1)*h0 + (-1)*h1 + (1)*h2 + (1)*h3
    · change center4 y 1 = center4 x 3
      unfold center4
      linear_combination (-1)*h0 + (3)*h1 + (1)*h2 + (3)*h3
  · obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    have h0 : x 0+y 3=x 2+y 2 := by simpa [hA,hB,permTable] using plus 0
    have h1 : x 0-y 3=x 1-y 1 := by simpa [hA,hC,permTable] using minus 0
    have h2 : x 1+y 2=x 3+y 3 := by simpa [hA,hB,permTable] using plus 1
    have h3 : x 1-y 2=x 0-y 0 := by simpa [hA,hC,permTable] using minus 1
    have h4 : x 2+y 1=x 0+y 0 := by simpa [hA,hB,permTable] using plus 2
    have h5 : x 2-y 1=x 3-y 3 := by simpa [hA,hC,permTable] using minus 2
    have h6 : x 3+y 0=x 1+y 1 := by simpa [hA,hB,permTable] using plus 3
    have h7 : x 3-y 0=x 2-y 2 := by simpa [hA,hC,permTable] using minus 3
    exfalso
    apply (by decide : (1:Fin 4)≠0)
    apply hx
    apply cancel4
    linear_combination (-2)*h1 + (1)*h2 + (1)*h3 + (1)*h4 + (-1)*h5

end ToroidalQueens
