import Mathlib

/-! Independent exact numerical replay of the compact spectral domain of the
    proof. It uses a fixed mesh, rational positive series at rectangle corners,
    the cotangent recurrence, and binomial bounds for the exponential. -/

namespace SpectrumCheck

structure Box where
  lo : ℚ
  hi : ℚ
deriving Inhabited

def point (x : ℚ) : Box := ⟨x,x⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi, a.hi-b.lo⟩
def times (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩

def precision : ℤ := 2^110

/-- For nonnegative x, use (1-x/N)^N ≤ exp(-x) ≤ (1+x/N)^(-N),
    N=2^45. Squarings round outwards to multiples of 2^(-110). -/
def expNeg (x : ℚ) : Box := Id.run do
  if x ≥ 120 then return ⟨0, 1/(precision : ℚ)⟩
  let a : ℚ := x/(2^45)
  let mut lower : ℤ := ⌊(1-a)*(precision : ℚ)⌋
  let mut upper : ℤ := ⌈(1/(1+a))*(precision : ℚ)⌉
  for _ in [:45] do
    lower := (lower*lower)/precision
    upper := -((-(upper*upper))/precision)
  return ⟨(lower : ℚ)/precision, (upper : ℚ)/precision⟩

/-- Coefficients of 1-u*cot(u) in y=u^2. If d is that series then
    2*y*d' = y-d+d^2. In particular c_l=d_l/l in the proof. -/
def cotCoeffs : Array ℚ := Id.run do
  let mut ds : Array ℚ := #[0]
  for j in [1:17] do
    let mut total : ℚ := if j=1 then 1 else 0
    for i in [1:j] do
      total := total + ds[i]! * ds[j-i]!
    ds := ds.push (total / (2*j+1 : ℕ))
  return ds

def certBox (ds : Array ℚ) (s : ℕ) (zl zh : ℚ) : Bool := Id.run do
  let tau : ℚ := 1/10^12
  let mut total1 := point 0
  let mut total2 := point 0
  let mut total3 := point 0
  let a : ℚ := (s : ℚ)/2
  for j in [1:8] do
    let jj : ℚ := (j*j : ℕ)
    -- Monotonicity gives the upper corner z=zh, xi=3*zh/16000.
    let y := jj*3*zh/16000
    let mut correction := tau
    let mut v1 := tau
    let mut v2 := tau
    let mut v3 := tau
    for l in [1:17] do
      let cl := ds[l]! / (l : ℚ)
      let bl := cl*((9 : ℚ)^l-1)/(2*4^l)
      let p := (16000*bl+cl*a^(2*l))*y^l
      let q : ℚ := (2*l : ℕ)
      correction := correction + (if l=1 then cl*a^2*y else p)
      v1 := v1+q*p
      v2 := v2+q^2*p
      v3 := v3+q^3*p
    -- The lower corner xi=0 only contributes p_1 = jj*zl.
    let u : Box := ⟨2*jj*zl-3,v1-3⟩
    let v : Box := ⟨4*jj*zl,v2⟩
    let w : Box := ⟨8*jj*zl,v3⟩
    let weight : Box :=
      ⟨jj*(expNeg ((jj-1)*zh+correction)).lo,
       jj*(expNeg ((jj-1)*zl)).hi⟩
    let uu := times u u
    total1 := plus total1 (times weight u)
    total2 := plus total2 (times weight (minus uu v))
    total3 := plus total3 (times weight
      (plus (minus (times u uu) (times (point 3) (times u v))) w))
  let remainder : Box := ⟨-tau,tau⟩
  let p := plus total1 remainder
  let q := plus total2 remainder
  let r := plus total3 remainder
  let det := minus (plus (times q q) (times p q))
                   (plus (times p p) (times p r))
  return decide (0 < p.lo ∧ 0 < det.lo)

/-- Fixed grid: [1.2,2] in steps of 1/400; [2,5] in steps of 1/20;
    [5,25] in steps of 1/8. Each rectangle goes down to xi=0. -/
def mesh : List (ℕ × ℕ × ℕ) := [(480,800,400),(40,100,20),(40,200,8)]

def check : IO Unit := do
  let ds := cotCoeffs
  for s in [1,2] do
    let mut checked := 0
    for (start, stop, denominator) in mesh do
      for i in [start:stop] do
        let left := (i : ℚ)/denominator
        let right := ((i+1 : ℕ) : ℚ)/denominator
        unless certBox ds s left right do
          throw <| IO.userError s!"unresolved s={s}, z=[{left},{right}]"
        checked := checked+1
    IO.println s!"s={s}: {checked} rational rectangles PASS"

#eval check

end SpectrumCheck
