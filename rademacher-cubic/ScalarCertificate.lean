import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RademacherCubic

structure Box where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

def Box.outer (r : Box) : Prop :=
  (1 + r.a)^2 * r.c^2 - r.d^4 / 12 + (12/13 : ℚ) * (1-r.b^2)^2 >
    (13/10 : ℚ) * (1 + max 0 (r.d^2-1+r.b^2)/13)^2
deriving instance Decidable for Box.outer

def Box.central (r : Box) : ℚ :=
  if r.a = 0 then 2*r.d else min (2*r.d) ((48/125 : ℚ)*r.d^2/r.a)

def Box.lower (r : Box) : ℚ :=
  3*(1-r.b) + (3/2 : ℚ)*r.a^2 - 91/100 - (11/10 : ℚ)*min (1-r.a) r.d +
  (9/20 : ℚ)*r.c^2 - r.central -
  (46/32 : ℚ)*r.d^4*(1/(2-r.b)^3+1/(2+r.a)^3+7/54)

def admissible (z u : ℝ) : Prop :=
  (1+z)^2*u^2-u^4/12+(12/13:ℝ)*(1-z^2)^2 ≤
  (13/10:ℝ)*(1+max 0 (u^2-1+z^2)/13)^2

noncomputable def gap (z u e : ℝ) : ℝ :=
  3*(1-z)+(3/2:ℝ)*z^2-91/100-(11/10:ℝ)*min (1-z) u+(9/20:ℝ)*u^2-e-
  (46/32:ℝ)*u^4*(1/(2-z)^3+1/(2+z)^3+7/54)

structure Inside (r : Box) (z u : ℝ) : Prop where
  ha : 0 ≤ (r.a : ℝ)
  haz : (r.a : ℝ) ≤ z
  hzb : z ≤ (r.b : ℝ)
  hb : (r.b : ℝ) ≤ 1
  hc : 0 ≤ (r.c : ℝ)
  hcu : (r.c : ℝ) ≤ u
  hud : u ≤ (r.d : ℝ)


private theorem outside_impossible {r : Box} {z u : ℝ} (i : Inside r z u)
    (hdomain : admissible z u) (ho : r.outer) : False := by
  obtain ⟨ha, haz, hzb, hb, hc, hcu, hud⟩ := i
  have hz : 0 ≤ z := ha.trans haz
  have hu : 0 ≤ u := hc.trans hcu
  have hb0 : 0 ≤ (r.b:ℝ) := hz.trans hzb
  have hd : 0 ≤ (r.d:ℝ) := hu.trans hud
  have hbs : 0 ≤ 1 - (r.b:ℝ)^2 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hs₁ : (1+(r.a:ℝ))^2*(r.c:ℝ)^2 ≤ (1+z)^2*u^2 := by gcongr
  have hs₂ : u^4 ≤ (r.d:ℝ)^4 := by gcongr
  have hs₃ : (1-(r.b:ℝ)^2)^2 ≤ (1-z^2)^2 := by gcongr
  have hs₄ : (1+max 0 (u^2-1+z^2)/13)^2 ≤
      (1+max 0 ((r.d:ℝ)^2-1+(r.b:ℝ)^2)/13)^2 := by gcongr
  unfold Box.outer at ho
  have hreal : (1+(r.a:ℝ))^2*(r.c:ℝ)^2-(r.d:ℝ)^4/12+
      (12/13:ℝ)*(1-(r.b:ℝ)^2)^2 >
      (13/10:ℝ)*(1+max 0 ((r.d:ℝ)^2-1+(r.b:ℝ)^2)/13)^2 := by
    have measured := (Rat.cast_lt (K := ℝ)).mpr ho
    push_cast at measured
    exact measured
  unfold admissible at hdomain
  linarith

private theorem central_bound {r : Box} {z u e : ℝ} (i : Inside r z u)
    (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2) :
    e ≤ (r.central : ℝ) := by
  obtain ⟨ha, haz, _, _, hc, hcu, hud⟩ := i
  have hu := hc.trans hcu
  unfold Box.central
  split
  · push_cast
    linarith
  · rename_i hn
    have hna : (r.a:ℝ) ≠ 0 := by exact_mod_cast hn
    have hpa := lt_of_le_of_ne ha (Ne.symm hna)
    push_cast
    apply le_min
    · linarith
    · apply (le_div_iff₀ hpa).mpr
      have hm : (r.a:ℝ)*e ≤ z*e := by gcongr
      have hp : u^2 ≤ (r.d:ℝ)^2 := by gcongr
      linarith

private theorem lower_bound {r : Box} {z u e : ℝ} (i : Inside r z u)
    (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2) :
    (r.lower : ℝ) ≤ gap z u e := by
  have hcent := central_bound i he he₁ he₂
  obtain ⟨ha, haz, hzb, hb, hc, hcu, hud⟩ := i
  have hz := ha.trans haz
  have hu := hc.trans hcu
  have hd := hu.trans hud
  have hb0 := hz.trans hzb
  have hp : (r.a:ℝ)^2 ≤ z^2 := by gcongr
  have hq : (r.c:ℝ)^2 ≤ u^2 := by gcongr
  have hmin : min (1-z) u ≤ min (1-(r.a:ℝ)) (r.d:ℝ) := by gcongr
  have htwo : 0 < 2-(r.b:ℝ) := by linarith
  have hden : 0 < 2+(r.a:ℝ) := by linarith
  have hden' : 0 < 2+z := by linarith
  have hrev : 0 < 2-z := by linarith
  have ht : u^4*(1/(2-z)^3+1/(2+z)^3+7/54) ≤
      (r.d:ℝ)^4*(1/(2-(r.b:ℝ))^3+1/(2+(r.a:ℝ))^3+7/54) := by gcongr
  unfold Box.lower gap
  push_cast
  linarith


private def good (r : Box) : Bool := decide (r.outer ∨ 0 < r.lower)
private def zm (r : Box) := (r.a+r.b)/2
private def um (r : Box) := (r.c+r.d)/2

private def cover : ℕ → Box → Bool
  | 0, r => good r
  | k+1, r => good r || (if r.d-r.c < r.b-r.a then
      cover k {r with b := zm r} && cover k {r with a := zm r}
    else cover k {r with d := um r} && cover k {r with c := um r})

private theorem leaf_sound {r : Box} {z u e : ℝ} (i : Inside r z u)
    (ha : admissible z u) (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2)
    (h : good r = true) : 0 < gap z u e := by
  have alt : r.outer ∨ 0 < r.lower := of_decide_eq_true h
  obtain h₁ | h₂ := alt
  · exact (outside_impossible i ha h₁).elim
  · exact (Rat.cast_pos.mpr h₂).trans_le (lower_bound i he he₁ he₂)

private theorem cover_sound (k : ℕ) {r : Box} {z u e : ℝ} (i : Inside r z u)
    (ha : admissible z u) (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2)
    (h : cover k r = true) : 0 < gap z u e := by
  induction k generalizing r with
  | zero => exact leaf_sound i ha he he₁ he₂ h
  | succ k ih =>
    simp only [cover, Bool.or_eq_true] at h
    obtain hl | hs := h
    · exact leaf_sound i ha he he₁ he₂ hl
    · split at hs
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
        have hm : (zm r : ℝ) = ((r.a:ℝ)+(r.b:ℝ))/2 := by unfold zm; push_cast; rfl
        have lo : (r.a:ℝ) ≤ (zm r:ℝ) := by linarith [i.haz,i.hzb]
        have hi : (zm r:ℝ) ≤ (r.b:ℝ) := by linarith [i.haz,i.hzb]
        by_cases hz : z ≤ (zm r:ℝ)
        · exact ih (r := {r with b := zm r}) ⟨i.ha,i.haz,hz,hi.trans i.hb,i.hc,i.hcu,i.hud⟩ h₁
        · exact ih (r := {r with a := zm r}) ⟨i.ha.trans lo,le_of_not_ge hz,i.hzb,i.hb,i.hc,i.hcu,i.hud⟩ h₂
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
        have hm : (um r : ℝ) = ((r.c:ℝ)+(r.d:ℝ))/2 := by unfold um; push_cast; rfl
        have lo : (r.c:ℝ) ≤ (um r:ℝ) := by linarith [i.hcu,i.hud]
        by_cases hu : u ≤ (um r:ℝ)
        · exact ih (r := {r with d := um r}) ⟨i.ha,i.haz,i.hzb,i.hb,i.hc,i.hcu,hu⟩ h₁
        · exact ih (r := {r with c := um r}) ⟨i.ha,i.haz,i.hzb,i.hb,i.hc.trans lo,le_of_not_ge hu,i.hud⟩ h₂

private def start : Box := ⟨0,1,0,5/4⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem checked : cover 13 start = true := by decide +kernel

/-- PROOF.md, (4)–(5). The parameter e covers the continuous interpretation at z = 0. -/
theorem scalar_certificate {z u e : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 5/4) (ha : admissible z u)
    (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2) :
    0 < gap z u e := by
  apply cover_sound 13 (r := start) _ ha he he₁ he₂ checked
  constructor <;> norm_num [start] <;> assumption


/-- The explicit lower bound for the normalized gain in §5.1, given the
conditional moment estimates. Here u² = V, t₃ = U, t₄ = L₄ and rem = R/A. -/
theorem bulk_gain_algebra {m z u t₃ t₄ c J rem e : ℝ}
    (hm : 12 ≤ m) (hz : 0 ≤ z) (hz' : z ≤ 1) (hu : 0 < u) (hu' : u ≤ 5/4)
    (had : admissible z u) (he : 0 ≤ e) (he₁ : e ≤ 2*u) (he₂ : z*e ≤ 48/125*u^2)
    (h₃ : -(min (1-z) u)*u^2 ≤ t₃) (h₄ : t₄ ≤ u^4)
    (hpos : 0 ≤ 4*u^2 + 4*t₃ + t₄) (hc : c ≤ 9/40) (hJ : 27/40 ≤ J)
    (hrem : rem ≤ u^2*(e+(46/32:ℝ)*u^4*(1/(2-z)^3+1/(2+z)^3+7/54))) :
    0 < (3*m*(1-z)/(m-1) + 3*z^2*(m+z)/(2*(m+z^2)))*u^2 +
      J*u^4 + 2*m/(m-1)*t₃ - c*((4+2*z^2*(1-z^2)/(m+z^2))*u^2+4*t₃+t₄) - rem := by
  have hgap := scalar_certificate hz hz' hu.le hu' had he he₁ he₂
  have hgap' := mul_pos (sq_pos_of_pos hu) hgap
  unfold gap at hgap'
  have hm₁ : 0 < m-1 := by linarith
  have hD : 0 < m+z^2 := by nlinarith [sq_nonneg z]
  have hz₂ : z^2 ≤ z := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  have hz₃ : z^2 ≤ 1 := hz₂.trans hz'
  have hMf : 3/2*z^2 ≤ 3*z^2*(m+z)/(2*(m+z^2)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz₂)]
  have hK := mul_le_mul_of_nonneg_right hMf (sq_nonneg u)
  have hs : 2*z^2*(1-z^2)/(m+z^2) ≤ 1/24 := by
    apply (div_le_iff₀ hD).mpr
    nlinarith [sq_nonneg (2*z^2-1),sq_nonneg z]
  have hs0 : 0 ≤ 2*z^2*(1-z^2)/(m+z^2) := by
    apply div_nonneg _ hD.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hz₃)
  have hb : 0 ≤ (4+2*z^2*(1-z^2)/(m+z^2))*u^2+4*t₃+t₄ := by
    nlinarith [mul_nonneg hs0 (sq_nonneg u)]
  have hpen :
      c*((4+2*z^2*(1-z^2)/(m+z^2))*u^2+4*t₃+t₄) ≤
        (9/40)*((4+1/24)*u^2+4*t₃+t₄) := by
    calc
      _ ≤ (9/40)*((4+2*z^2*(1-z^2)/(m+z^2))*u^2+4*t₃+t₄) :=
        mul_le_mul_of_nonneg_right hc hb
      _ ≤ _ := by gcongr
  have hx : 0 ≤ 3*(1-z)*u^2 + 2*t₃ := by
    have hmin := mul_le_mul_of_nonneg_right (min_le_left (1-z) u) (sq_nonneg u)
    nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg u)]
  have hdiv : 0 ≤ 3*(1-z)/(m-1)*u^2 + 2/(m-1)*t₃ := by
    calc
      0 ≤ (3*(1-z)*u^2+2*t₃)/(m-1) := div_nonneg hx hm₁.le
      _ = _ := by ring
  have hfirst : 3*m*(1-z)/(m-1) = 3*(1-z)+3*(1-z)/(m-1) := by
    field_simp
    ring
  have hsecond : 2*m/(m-1) = 2+2/(m-1) := by
    field_simp
    ring
  rw [hfirst,hsecond]
  have hju := mul_le_mul_of_nonneg_right hJ (show 0 ≤ u^4 by positivity)
  linarith only [hgap',hju,hK,hrem,hpen,h₃,h₄,hdiv,sq_nonneg u]

#print axioms RademacherCubic.scalar_certificate
#print axioms RademacherCubic.bulk_gain_algebra
end RademacherCubic
