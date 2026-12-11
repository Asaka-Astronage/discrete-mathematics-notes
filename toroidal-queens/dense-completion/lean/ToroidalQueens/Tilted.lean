module
public import ToroidalQueens.Coordinates

@[expose] public section
namespace ToroidalQueens
open Finset
variable {n : ℕ} [NeZero n]
def tiltTime (q : Cube n) := q 0+q 1
def tiltPos (q : Cube n) : Plane n := ![q 0,q 2]

omit [NeZero n] in
theorem tilt_horizontal {S : Finset (Cube n)} (hi : IsQueenIndep S) : Horizontal S tiltPos tiltTime := by
  intro j x hx y hy e
  have time : x 0+x 1=y 0+y 1 := congrArg Prod.fst e
  obtain ⟨s,ht⟩ := aligned_plane.mpr (show ∃ l,label l (tiltPos x)=label l (tiltPos y) from ⟨j,congrArg Prod.snd e⟩)
  have x0 : x 0=y 0 ∨ x 0=y 0+s ∨ x 0=y 0-s := ht 0
  have x2 : x 2=y 2 ∨ x 2=y 2+s ∨ x 2=y 2-s := ht 1
  apply hi hx hy
  refine ⟨s,?_⟩
  intro i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact x0
  · rcases x0 with h|h|h
    · left; linear_combination time-h
    · right; right; linear_combination time-h
    · right; left; linear_combination time-h
  · exact x2

omit [NeZero n] in
private theorem rate_exists (hn : Odd n) {v : Cube n} (hv : Signed v) (ne : tiltTime v≠0) :
    ∃ r : ZMod n, r*(v 0+v 1)=1 := by
  have hu : IsUnit (2:ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_right.mpr hn).symm
  obtain ⟨a,ha⟩ := hu
  have h : (↑a⁻¹ : ZMod n)*2=1 := by rw [←ha]; simp
  change v 0+v 1≠0 at ne
  rcases hv 0 with x|x|x <;> rcases hv 1 with y|y|y <;> rw [x,y] at ne ⊢
  all_goals first
    | exact False.elim (ne (by ring1))
    | exact ⟨1,by ring1⟩
    | exact ⟨-1,by ring1⟩
    | exact ⟨↑a⁻¹,by linear_combination h⟩
    | exact ⟨-(↑a⁻¹),by linear_combination h⟩

omit [NeZero n] in
private theorem tilt_proj {S : Finset (Cube n)} (hi : IsQueenIndep S)
    (P : Cube n) (v : Cube n) (hv : Signed v) {r : ZMod n} (rate : r*(v 0+v 1)=1) :
    Set.InjOn (transverse (fun q => tiltPos q-tiltPos P) (fun q => tiltTime q-tiltTime P)
      (![r*v 0,r*v 2] : Plane n)) ↑S := by
  intro x hx y hy e
  let s := ((x 0+x 1)-(y 0+y 1))*r
  have d0 := congrFun e 0
  have d2 := congrFun e 1
  change x 0-P 0-((x 0+x 1)-(P 0+P 1))*(r*v 0)=y 0-P 0-((y 0+y 1)-(P 0+P 1))*(r*v 0) at d0
  change x 2-P 2-((x 0+x 1)-(P 0+P 1))*(r*v 2)=y 2-P 2-((y 0+y 1)-(P 0+P 1))*(r*v 2) at d2
  have all (i) : x i=y i+s*v i := by
    fin_cases i <;> dsimp [s]
    · change x 0=y 0+_*v 0; linear_combination d0
    · change x 1=y 1+_*v 1; linear_combination -d0 - (x 0+x 1-y 0-y 1)*rate
    · linear_combination d2
  apply hi hx hy
  refine ⟨s,fun i => ?_⟩
  rcases hv i with h|h|h <;> simp [all i,h,sub_eq_add_neg]

theorem tilted_single_gives_coordinate {S : Finset (Cube n)} (hi : IsQueenIndep S)
    (cov : Covered S) (hc : S.card+4=n^2) (hn : Odd n) {a}
    (one : (level S tiltTime a).card+1=n) :
    ∃ i : Fin 3, ∃ b, (level S (fun q => q i) b).card+1=n := by
  classical
  obtain ⟨p,prop⟩ := one_proposal (tilt_horizontal hi) hn one
  let P : Cube n := ![p 0,a-p 0,p 1]
  have Pt : tiltTime P=a := by simp [tiltTime,P]
  have Pu : tiltPos P=p := by funext i; fin_cases i <;> rfl
  let u := fun q : Cube n => tiltPos q-tiltPos P
  let t := fun q : Cube n => tiltTime q-tiltTime P
  have hor : Horizontal S u t := centered_horizontal (tilt_horizontal hi) _ _
  have vac : Vacant S u t := centered_vacant (by rw [Pt,Pu]; exact prop)
  obtain ⟨q,qs,h⟩ := cov P
  have ne : tiltTime q≠tiltTime P := by
    intro e
    obtain ⟨s,ht⟩ := h
    have al : Aligned (tiltPos q) (tiltPos P) := by
      refine ⟨s,?_⟩
      intro i; fin_cases i
      · exact ht 0
      · exact ht 2
    obtain ⟨j,he⟩ := aligned_plane.mp al
    exact prop q qs (e.trans Pt) j (Pu ▸ he)
  rcases aligned_iff_line.mp h with e|⟨v,hv,s,ht⟩
  · exact False.elim (ne (congrArg tiltTime e))
  have dt : t q=s*(v 0+v 1) := by
    change q 0+q 1-(P 0+P 1)=_
    rw [ht 0,ht 1]; ring
  have vn : tiltTime v≠0 := by
    intro z
    exact ne (sub_eq_zero.mp (dt.trans (by change s*tiltTime v=0; rw [z,mul_zero])))
  obtain ⟨r,rate⟩ := rate_exists hn hv.2 vn
  let w : Plane n := ![r*v 0,r*v 2]
  have iw : Set.InjOn (transverse u t w) ↑S := tilt_proj hi P v hv.2 rate
  have blocked : (0:Plane n)∈S.image (transverse u t w) := by
    refine mem_image.mpr ⟨q,qs,funext fun i => ?_⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change q 0-P 0-t q*(r*v 0)=0; rw [ht 0,dt]; linear_combination -(s*v 0)*rate
    · change q 2-P 2-t q*(r*v 2)=0; rw [ht 2,dt]; linear_combination -(s*v 2)*rate
  have useX {v' : Plane n} (proj : Set.InjOn (transverse u t v') ↑S)
      (bl : 0∈S.image (transverse u t v')) (z : v' 0=0) :
      (level S (fun q => q 0) (P 0)).card+1=n := by
    have eq : inPlane S u t v' 0 0=level S (fun q => q 0) (P 0) := by
      ext q; simp only [inPlane,level,mem_filter]
      change (_ ∧ q 0-P 0-t q*v' 0=0) ↔ _
      simp [z,sub_eq_zero]
    rw [←eq]; exact blocked_plane_single hn hc hor vac proj bl 0
  by_cases zero : v 0=0
  · exact ⟨0,_,useX iw blocked (by simp [w,zero])⟩
  by_cases yzero : v 1=0
  · have w1 : w 0=1 := by simpa [w,yzero] using rate
    have eq : inPlane S u t w 0 0=level S (fun q => q 1) (P 1) := by
      ext q; simp only [inPlane,level,mem_filter]
      apply and_congr_right; intro _
      change q 0-P 0-t q*w 0=0 ↔ _
      rw [w1,mul_one]
      change q 0-P 0-((q 0+q 1)-(P 0+P 1))=0 ↔ q 1=P 1
      constructor <;> intro h <;> linear_combination -h
    exact ⟨1,_,eq ▸ blocked_plane_single hn hc hor vac iw blocked 0⟩
  have join : ∃ j,label j w=label j (0:Plane n) := by
    rcases (hv.2 0).resolve_left zero with x|x <;> rcases hv.2 2 with z|z|z
    · exact ⟨1,by simp [label,w,z]⟩
    · exact ⟨3,by simp [label,w,x,z]⟩
    · exact ⟨2,by simp [label,w,x,z]⟩
    · exact ⟨1,by simp [label,w,z]⟩
    · exact ⟨2,by simp [label,w,x,z]⟩
    · exact ⟨3,by simp [label,w,x,z]⟩
  obtain ⟨j,hj⟩ := join
  let vy : Cube n := ![0,1,0]
  have sv : Signed vy := by intro l; fin_cases l <;> simp [vy]
  have iz : Set.InjOn (transverse u t (0:Plane n)) ↑S := by
    have g := tilt_proj hi P vy sv (r := 1) (by simp [vy])
    have e : (![1*vy 0,1*vy 2] : Plane n)=0 := by funext l; fin_cases l <;> simp [vy]
    exact e ▸ g
  exact ⟨0,_,useX iz (propagate_block hn hc hor vac iw iz hj blocked) rfl⟩

end ToroidalQueens
