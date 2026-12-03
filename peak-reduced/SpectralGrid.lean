import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Independent replay of the compact spectral certificate.  This implementation
expands F(x(1+s)) directly to third order.  The Python checker uses three
Euler logarithmic derivatives instead.  Endpoints are exact dyadic rationals.
-/

namespace PeakHeightGrid

private def scale : Int := 2^80

structure Box where
  lo : Int
  hi : Int
  valid : Bool := true
  deriving Inhabited, Repr

private def num (n : Int) : Box := ⟨n*scale, n*scale, true⟩
private def rat (p q : Int) : Box :=
  ⟨(p*scale)/q, -((-p*scale)/q), decide (0 < q)⟩

instance (n : Nat) : OfNat Box n := ⟨num n⟩
instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo, a.hi+b.hi, a.valid && b.valid⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo,a.valid⟩⟩
instance : Sub Box := ⟨fun a b => a + (-b)⟩
instance : Mul Box := ⟨fun a b =>
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s) / scale, -((-(max (max p q) (max r s)))/scale),
   a.valid && b.valid⟩⟩
instance : Div Box := ⟨fun a b =>
  a * ⟨scale^2 / b.hi, -((-scale^2)/b.lo), b.valid && decide (0 < b.lo)⟩⟩

private def pos (a : Box) : Bool := a.valid && decide (0 < a.lo)
private def rounding : Box := ⟨-1,1,true⟩
private def omitted : Box :=
  ⟨(-scale)/(10^12), -((-scale)/(10^12)), true⟩

private def trigCoef (off : Nat) : List Box := (List.range 17).map fun j =>
  rat ((-1 : Int)^j) ((2*j+off).factorial : Int)
private def cosCoef := trigCoef 0
private def sincCoef := trigCoef 1
private def coscCoef := trigCoef 2
private def logCoef : List Box := (List.range 30).map fun (j : Nat) => rat 1 ((j+1 : Nat) : Int)
private def expCoef : List Box := (List.range 17).map fun j =>
  rat ((-1 : Int)^j) (j.factorial : Int)

private def horner (x : Box) (coefs : List Box) : Box :=
  coefs.foldr (fun a v => a+x*v) 0

structure Trig where
  co : Box
  si : Box
  logRatio : Box
  deriving Inhabited

private def trig (v : Box) : Trig :=
  let v := {v with valid := v.valid && decide (0 ≤ v.lo ∧ v.hi ≤ scale)}
  let a := rat 2 3 * (horner v coscCoef + rounding)
  let z := v*a
  let z := {z with valid := z.valid && decide (z.hi ≤ scale/4)}
  let tail : Box := ⟨0,scale/2^59,true⟩
  ⟨horner v cosCoef + rounding, horner v sincCoef + rounding,
   -a*(horner z logCoef + tail)⟩

private def expMinusAt (p : Int) : Box :=
  if p < 0 then ⟨0,0,false⟩
  else if p ≥ 50*scale then ⟨0,scale / 2^70,true⟩
  else
    let x : Box := ⟨p/1024, -((-p)/1024),true⟩
    (List.range 10).foldl (fun v _ => v*v) (horner x expCoef + rounding)

private def expNonpos (a : Box) : Box :=
  let lower := expMinusAt (-a.lo)
  let upper := expMinusAt (-a.hi)
  ⟨lower.lo,upper.hi,a.valid && lower.valid && upper.valid⟩

/-- Coefficients of Δ, Δ² and Δ³, with constant coefficient understood to be 1. -/
structure Triple where
  first : Box
  second : Box
  third : Box
  deriving Inhabited

private def times (a b : Triple) : Triple :=
  ⟨a.first+b.first, a.second+a.first*b.first+b.second,
   a.third+a.second*b.first+a.first*b.second+b.third⟩

private def mode (K beta : Box) (d k : Nat) (baseTrig baseHalf : Trig) : Triple := Id.run do
  let k2 := num (k^2)
  let v := k2*beta
  let g := trig v
  let halfv := if d == 1 then v/4 else v
  let gh := if d == 1 then trig halfv else g
  let p := gh.co/gh.si
  let lambdaK := 1+2*g.co
  -- sin(u(1+Δ))/sin(u) = 1+pΔ-u²Δ²/2-pu²Δ³/6 + O(Δ⁴).
  let sine : Triple := ⟨p,-halfv/2,-p*halfv/6⟩
  let weight := times ⟨1,0,0⟩ (times sine sine)
  -- λ(new)/λ(old) = 1+v*(s1 Δ+s2 Δ²+s3 Δ³)+O(Δ⁴).
  let s1 := -2*g.si/lambdaK
  let s2 := -g.co/lambdaK
  let s3 := v*g.si/(3*lambdaK)
  let l := K*k2
  let p2 := l*(l-v)/2
  let p3 := l*(l-v)*(l-2*v)/6
  let spectral : Triple := ⟨l*s1,l*s2+p2*s1*s1,
    l*s3+2*p2*s1*s2+p3*s1*s1*s1⟩
  let q := times weight spectral
  let w := if k == 1 then (1 : Box) else
    let amp := gh.si/baseHalf.si
    k2*amp*amp*expNonpos (K*(k2*g.logRatio-baseTrig.logRatio))
  return ⟨w*q.first,w*q.second,w*q.third⟩

private def certified (K beta : Box) (d : Nat) : Bool := Id.run do
  let baseTrig := trig beta
  let baseHalf := if d == 1 then trig (beta/4) else baseTrig
  let mut q : Triple := ⟨0,0,0⟩
  for j in List.range 12 do
    let a := mode K beta d (j+1) baseTrig baseHalf
    q := ⟨q.first+a.first,q.second+a.second,q.third+a.third⟩
  -- Δ=(1+s)⁻¹-1; undo the change of variable and take ordinary derivatives.
  let g1 := -q.first + omitted
  let g2 := 2*(q.first+q.second) + omitted
  let g3 := -6*(q.first+2*q.second+q.third) + omitted
  return pos g1 && pos (g2*g2-g1*g3)

private def cover (d : Nat) : Nat → Box → Box → Option Nat
  | 0, _, _ => none
  | fuel+1, K, beta => do
    if certified K beta d then return 1
    if K.hi-K.lo > 50*(beta.hi-beta.lo) then
      let m := (K.lo+K.hi)/2
      let a ← cover d fuel {K with hi := m} beta
      let b ← cover d fuel {K with lo := m} beta
      return a+b
    else
      let m := (beta.lo+beta.hi)/2
      let a ← cover d fuel K {beta with hi := m}
      let b ← cover d fuel K {beta with lo := m}
      return a+b

def run (d : Nat) : Option Nat := do
  let mut leaves := 0
  for j in List.range 97 do
    let lower := if j == 0 then rat 37 10 else num (j+3)
    let upper := num (j+4)
    let sub ← cover d 30 ⟨lower.lo,upper.hi,true⟩ ⟨0,(upper/20000).hi,true⟩
    leaves := leaves+sub
  return leaves

private def boxPower (a : Box) (n : Nat) : Box := Id.run do
  let mut acc : Box := 1
  let mut factor := a
  let mut exponent := n
  for _ in List.range (n.log2+1) do
    if exponent % 2 == 1 then acc := acc*factor
    factor := factor*factor
    exponent := exponent/2
  return acc

private def firstEigen (h d : Nat) : Box :=
  let x := rat (2*h+2+d) 2
  let pi : Box := ⟨(rat 314159 100000).lo,(rat 314160 100000).hi,true⟩
  let t := pi/x
  let z := t*t
  let z := {z with valid := z.valid && decide (0 ≤ z.lo ∧ z.hi ≤ 4*scale)}
  1+2*(horner z cosCoef+rounding)

private def checkSmall (d : Nat) : Bool := (List.range 8).all fun i => Id.run do
  let h := i+1
  if d == 1 && h == 1 then return true
  let x := rat (2*h+2+d) 2
  let w := num (d*d)/(x*x*x)
  let l := firstEigen h d
  let a := boxPower (1/l) 20000 + boxPower (firstEigen (h-1) d / l) 20000
  let b := boxPower (firstEigen (h-1) d * firstEigen (h+1) d / (l*l)) 20000
  return pos (w-a) && pos (w*w-b)

#guard checkSmall 2 && checkSmall 1

#eval (run 2, run 1)
#guard (run 2).isSome && (run 1).isSome

end PeakHeightGrid

namespace PeakHeightGrid

/-- Meaning of a successful dyadic enclosure, for arbitrary real inputs. -/
def Box.Encloses (a : Box) (x : ℝ) : Prop :=
  a.valid = true ∧ (a.lo : ℝ) ≤ x*(scale : ℝ) ∧ x*(scale : ℝ) ≤ (a.hi : ℝ)

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem floor_bound (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

private theorem ceil_bound (a b : Int) (hb : 0 < b) :
    (a : ℝ) ≤ ((-((-a)/b) : Int) : ℝ) * (b : ℝ) := by
  have hf := floor_bound (-a) b hb
  push_cast at *
  linarith

private theorem corners {l x u t : ℝ} (h₁ : l ≤ x) (h₂ : x ≤ u) :
    min (l*t) (u*t) ≤ x*t ∧ x*t ≤ max (l*t) (u*t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right h₁ ht),
           (mul_le_mul_of_nonneg_right h₂ ht).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right h₂ ht),
           (mul_le_mul_of_nonpos_right h₁ ht).trans (le_max_left ..)⟩

theorem encloses_add {a b : Box} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a+b).Encloses (x+y) := by
  rcases ha with ⟨av,al,ah⟩
  rcases hb with ⟨bv,bl,bh⟩
  change (a.valid && b.valid) = true ∧ (↑(a.lo+b.lo) : ℝ) ≤ _ ∧ _ ≤ (↑(a.hi+b.hi) : ℝ)
  simp only [av,bv,Bool.true_and,true_and,Int.cast_add,add_mul]
  exact ⟨add_le_add al bl,add_le_add ah bh⟩

theorem encloses_neg {a : Box} {x : ℝ} (ha : a.Encloses x) : (-a).Encloses (-x) := by
  rcases ha with ⟨av,al,ah⟩
  change a.valid = true ∧ (↑(-a.hi) : ℝ) ≤ _ ∧ _ ≤ (↑(-a.lo) : ℝ)
  simp only [av,true_and,Int.cast_neg,neg_mul,neg_le_neg_iff]
  exact ⟨ah,al⟩

theorem encloses_mul {a b : Box} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a*b).Encloses (x*y) := by
  rcases ha with ⟨av,al,ah⟩
  rcases hb with ⟨bv,bl,bh⟩
  let low := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let high := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  let s : ℝ := scale
  have h₁ := corners (t := (a.lo : ℝ)) bl bh
  have h₂ := corners (t := (a.hi : ℝ)) bl bh
  have h₃ := corners (t := y*s) al ah
  have hl : (low : ℝ) ≤ (x*s)*(y*s) := by
    dsimp [low]
    push_cast
    apply le_trans _ h₃.1
    apply min_le_min
    · simpa only [mul_comm] using h₁.1
    · simpa only [mul_comm] using h₂.1
  have hh : (x*s)*(y*s) ≤ (high : ℝ) := by
    dsimp [high]
    push_cast
    apply h₃.2.trans
    apply max_le_max
    · simpa only [mul_comm] using h₁.2
    · simpa only [mul_comm] using h₂.2
  change (a.valid && b.valid) = true ∧ (↑(low/scale) : ℝ) ≤ _ ∧ _ ≤ (↑(-((-high)/scale)) : ℝ)
  refine ⟨by simp [av,bv], ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    calc
      _ ≤ (low : ℝ) := floor_bound low scale (by norm_num [scale])
      _ ≤ _ := hl.trans_eq (by dsimp [s]; ring)
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    calc
      _ = (x*s)*(y*s) := by dsimp [s]; ring
      _ ≤ (high : ℝ) := hh
      _ ≤ _ := ceil_bound high scale (by norm_num [scale])

theorem encloses_div {a b : Box} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y)
    (hp : 0 < b.lo) : (a/b).Encloses (x/y) := by
  rcases hb with ⟨bv,bl,bh⟩
  have hbl : 0 < (b.lo : ℝ) := by exact_mod_cast hp
  have hys : 0 < y * (scale : ℝ) := lt_of_lt_of_le hbl bl
  have hy : 0 < y := pos_of_mul_pos_left hys scale_pos.le
  have hbh : 0 < (b.hi : ℝ) := hys.trans_le bh
  have hbi : 0 < b.hi := by exact_mod_cast hbh
  let inv : Box := ⟨scale^2/b.hi, -((-scale^2)/b.lo), b.valid && decide (0 < b.lo)⟩
  have hi : inv.Encloses y⁻¹ := by
    refine ⟨by simp [inv,bv,hp], ?_, ?_⟩
    · have hf := floor_bound (scale^2) b.hi hbi
      push_cast at hf
      change (↑(scale^2/b.hi) : ℝ) ≤ _
      apply (mul_le_mul_iff_left₀ hbh).mp
      apply hf.trans
      calc
        (scale : ℝ)^2 = (y⁻¹ * scale) * (y*scale) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left bh (mul_nonneg (inv_nonneg.mpr hy.le) scale_pos.le)
    · have hc := ceil_bound (scale^2) b.lo hp
      push_cast at hc
      change _ ≤ (↑(-((-scale^2)/b.lo)) : ℝ)
      apply (mul_le_mul_iff_left₀ hbl).mp
      apply le_trans _ hc
      calc
        _ ≤ (y⁻¹*scale)*(y*scale) :=
          mul_le_mul_of_nonneg_left bl (mul_nonneg (inv_nonneg.mpr hy.le) scale_pos.le)
        _ = (scale : ℝ)^2 := by field_simp
  exact (div_eq_mul_inv x y) ▸ encloses_mul ha hi

theorem encloses_sub {a b : Box} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a-b).Encloses (x-y) := by
  change (a + -b).Encloses (x-y)
  simpa only [sub_eq_add_neg] using encloses_add ha (encloses_neg hb)

theorem pos_sound {a : Box} {x : ℝ} (ha : a.Encloses x) (h : pos a = true) : 0 < x := by
  have hp : 0 < a.lo := by simpa [pos,ha.1] using h
  have hr : (0 : ℝ) < a.lo := by exact_mod_cast hp
  exact pos_of_mul_pos_left (lt_of_lt_of_le hr ha.2.1) scale_pos.le

theorem split_encloses {a : Box} {x : ℝ} (ha : a.Encloses x) (m : Int) :
    ({a with hi := m} : Box).Encloses x ∨ ({a with lo := m} : Box).Encloses x := by
  rcases le_total (x*(scale : ℝ)) (m : ℝ) with h|h
  · exact Or.inl ⟨ha.1,ha.2.1,h⟩
  · exact Or.inr ⟨ha.1,h,ha.2.2⟩

private theorem both_children (a b : Option Nat) (h :
    (do let x ← a; let y ← b; pure (x+y) : Option Nat).isSome = true) :
    a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all

/-- A successful recursive certificate places every real input in a certified leaf. -/
theorem cover_contains (d fuel : Nat) (a b : Box) (x y : ℝ)
    (ha : a.Encloses x) (hb : b.Encloses y) (hs : (cover d fuel a b).isSome = true) :
    ∃ A B : Box, A.Encloses x ∧ B.Encloses y ∧ certified A B d = true := by
  induction fuel generalizing a b with
  | zero => simp [cover] at hs
  | succ fuel ih =>
    by_cases ok : certified a b d = true
    · exact ⟨a, b, ha, hb, ok⟩
    by_cases cut : a.hi-a.lo > 50*(b.hi-b.lo)
    · rw [cover, ite_eq_right ok, ite_eq_left cut] at hs
      obtain ⟨hl,hr⟩ := both_children _ _ hs
      rcases split_encloses ha ((a.lo+a.hi)/2) with hlx|hrx
      · exact ih _ _ hlx hb hl
      · exact ih _ _ hrx hb hr
    · rw [cover, ite_eq_right ok, ite_eq_right cut] at hs
      obtain ⟨hl,hr⟩ := both_children _ _ hs
      rcases split_encloses hb ((b.lo+b.hi)/2) with hly|hry
      · exact ih _ _ ha hly hl
      · exact ih _ _ ha hry hr

end PeakHeightGrid
