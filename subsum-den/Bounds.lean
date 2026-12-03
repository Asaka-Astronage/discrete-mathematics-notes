import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum

/-! A second exact-arithmetic verifier for the 42 parameter boxes in PROOF.md.
It uses 1/128 cells, prefix integrals shared across boxes, and the first-order
bounds 127/128 <= exp(-1/128) <= 128/129. -/

namespace SubsumBounds

def precision : Nat := 2^80
def top : Nat := 4096
def den (r : Nat) : Nat := precision * 128^(r+1)
def frac (a b : Nat) : Rat := (a : Rat) / b
def down (x : Rat) : Nat := x.floor.toNat
def up (x : Rat) : Nat := x.ceil.toNat
def ceilDiv (a b : Nat) : Nat := (a+b-1)/b

/-- Fixed-point lower and upper bounds for Q*v(k/128). -/
def weights : Array (Nat × Nat) := Id.run do
  let mut lo := precision
  let mut hi := precision
  let mut out := #[]
  for _ in [:top+5] do
    out := out.push (lo*precision^2/(precision+lo)^2,
                     ceilDiv (hi*precision^2) ((precision+hi)^2))
    lo := lo*127/128
    hi := ceilDiv (hi*128) 129
  return out

structure Sums where
  low0 : Nat := 0
  low2 : Nat := 0
  up2 : Nat := 0
  up3 : Nat := 0
  up4 : Nat := 0
  flat2 : Nat := 0
  flat3 : Nat := 0
  flat4 : Nat := 0
  deriving Inhabited

/-- Integrals over [0,k/128], with moment-specific denominators den(r). -/
def prefixes : Array Sums := Id.run do
  let w := weights
  let mut b : Sums := {}
  let mut out := #[b]
  for k in [:top] do
    let v := w[k+5]!.1
    let u := w[k]!.2
    let y := k+5
    b := {low0 := b.low0+v, low2 := b.low2+v*k^2,
          up2 := b.up2+u*y^2, up3 := b.up3+u*y^3, up4 := b.up4+u*y^4,
          flat2 := b.flat2+precision/4*y^2, flat3 := b.flat3+precision/4*y^3,
          flat4 := b.flat4+precision/4*y^4}
    out := out.push b
  return out

structure Box where
  short : Bool
  lo8 : Nat
  hi8 : Nat -- zero denotes infinity
  deriving Repr

def boxes : List Box := [⟨true,8,8⟩] ++
  ([1,2,4,8,16].flatMap fun d => (List.range 8).map fun k =>
    ⟨false,d*(k+8),d*(k+9)⟩) ++ [⟨false,256,0⟩]

def moment (T : Array Sums) (box : Box) (lower : Bool) (field : Sums → Nat)
    (r : Nat) (cut : Nat := top) : Rat := Id.run do
  let mut n := 0
  for d in [1,2,4,8] do
    let len := if lower then 16*box.lo8/d-4 else
      if box.hi8=0 then top else 16*box.hi8/d
    n := n + field T[min top (min cut len)]!
  return frac n (den r)

def expBound (x : Rat) : Rat := frac 1 (2^down (10*x/7))
def threeHalves (x : Rat) : Rat := x * frac ((down (64^2*x)).sqrt+1) 64

def check (T : Array Sums) (box : Box) : Bool := Id.run do
  let m : Rat := if box.short then 513 else if box.hi8=0 then 32 else
    (max 32 (513*8/box.hi8) : Nat)
  let B := moment T box true Sums.low0 0
  let A := moment T box true Sums.low2 2
  let U2 := moment T box false (if box.short then Sums.flat2 else Sums.up2) 2 + 1/10000
  let U3 := moment T box false (if box.short then Sums.flat3 else Sums.up3) 3 + 1/10000
  let U4 := moment T box false (if box.short then Sums.flat4 else Sums.up4) 4 + 1/10000
  let ind := if box.short then (1/4 : Rat) else if box.hi8=0 then 9/16 else
    min (9/16) ((frac box.hi8 8)^2/4)
  if !(A*m^3 ≥ 100 && 9*U3^2 ≤ A^3*m && 8*U4 ≤ A^2*m && 64*ind ≤ A*m) then return false
  let low := (down (64^2*3*A/U4)).sqrt
  let high := up (64*4/B)
  let z0 := frac low 64
  let ze := frac high 64
  if !(0 < low && low < high && ze ≤ m && z0^2*U4 ≤ 3*A && z0^2*A*m ≥ 9 &&
       ze*B ≥ 4 && B*m/2 ≥ 5) then return false
  let outer := 16 * threeHalves (U2*m^3) * expBound (B*m/2)
  if outer ≥ 1/64 then return false
  let mut total : Rat := 0
  let pref := threeHalves (U2*m)
  for k in [:((high-low+1)/2)] do
    let l := low+2*k
    let r := min (l+2) high
    let a := frac l 64
    let b := frac r 64
    let part := moment T box true Sums.low2 2 (16384/r-4)
    let c := max (max (a^2*part/3) (a^2*A/2-b^4*U4/24)) (B-2/a)
    if c*m < 2 then return false
    total := total+(b^3-a^3)/3*pref*expBound (c*m)
  return total < 1/64

def allPass : Bool := (boxes.length == 42) && boxes.all (check prefixes)

/-- This numerical replay uses Lean's native evaluator. -/
theorem all_parameter_boxes_pass : allPass = true := by native_decide

#print axioms all_parameter_boxes_pass

end SubsumBounds
