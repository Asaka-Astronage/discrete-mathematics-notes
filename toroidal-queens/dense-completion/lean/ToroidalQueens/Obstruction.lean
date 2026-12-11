module
public import ToroidalQueens.Blockers
public import ToroidalQueens.Homotheties
public import ToroidalQueens.OddCompletion

@[expose] public section
namespace ToroidalQueens
open Finset
variable {d p : ℕ} [Fact p.Prime]

def block (x u : Board d p) := x-height x • u
noncomputable def blockers (x : Board d p) := (normals d p).image (block x)
noncomputable def obstruction (q : Board d p) := insert q (klarner d p \ blockers q)

private theorem block_inj {x : Board d p} (hx : height x≠0) : Function.Injective (block x) := by
  intro a b eq
  funext i
  exact mul_left_cancel₀ hx (sub_right_inj.mp (congrFun eq i))

theorem blockers_card (hp : M d<p) [Fact (2<p)] {x : Board d p} (hx : height x≠0) :
    (blockers x).card=M d := by
  rw [blockers,Finset.card_image_of_injective _ (block_inj hx),normals_card hp]

private theorem block_line (hp : M d<p) {v : Board d p} (hv : IsQueenDirection v) (x : Board d p) :
    block x (normalise v) ∈ klarner d p ∧ Aligned (block x (normalise v)) x := by
  constructor
  · simp [block,height_sub,normalise,height_smul,height_ne_zero hp hv]
  · apply aligned_iff_line.mpr
    right
    refine ⟨v,hv,-height x*(height v)⁻¹,fun i => ?_⟩
    simp [block,normalise]; ring

theorem mem_blockers_iff (hp : M d<p) {x b : Board d p} (outside : x ∉ klarner d p) :
    b∈blockers x ↔ b∈klarner d p ∧ Aligned b x := by
  constructor
  · intro hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact block_line hp (mem_directions.mp hv) x
  · rintro ⟨hb,hal⟩
    rcases aligned_iff_line.mp hal with rfl|⟨v,hv,t,ht⟩
    · exact False.elim (outside hb)
    have eq : b=x+t • v := funext ht
    have h := mem_klarner.mp hb
    rw [eq,height_add,height_smul] at h
    have tv := height_ne_zero hp hv
    refine mem_image.mpr ⟨normalise v,mem_image_of_mem _ (mem_directions.mpr hv),?_⟩
    funext j
    rw [eq]
    change x j-height x*((height v)⁻¹*v j)=x j+t*v j
    field_simp [tv]
    linear_combination -(v j)*h

private theorem noncollinear_blockers (hd : 3≤d) (hp : M d<p) {q : Board d p}
    (hq : height q≠0) : ¬ Collinear (blockers q) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  have ij : i≠j := by intro e; have := congrArg Fin.val e; contradiction
  have ik : i≠k := by intro e; have := congrArg Fin.val e; contradiction
  have jk : j≠k := by intro e; have h := congrArg Fin.val e; change (1:ℕ)=2 at h; omega
  let B (l : Fin d) := block q (normalise (axis l))
  have mem (l) : B l ∈ blockers q := mem_image_of_mem _ (mem_image_of_mem _ (mem_directions.mpr (axis_dir l)))
  have off (l m : Fin d) (ne : l≠m) : B l m=q m := by
    simp [B,block,normalise,axis,ne.symm]
  have on (l : Fin d) : B l l ≠ q l := by
    have h := height_ne_zero hp (axis_dir (p := p) l)
    simpa [B,block,normalise,axis,mul_ne_zero,hq] using
      (show (2:ZMod p)^l.val≠0 by simpa using h)
  rintro ⟨c,v,cover⟩
  obtain ⟨a,ha⟩ := cover _ (mem i)
  obtain ⟨b,hb⟩ := cover _ (mem j)
  obtain ⟨s,hs⟩ := cover _ (mem k)
  have ab : a≠b := by
    rintro rfl
    exact on i ((congrFun (ha.trans hb.symm) i).trans (off j i ij.symm))
  have diff : (a-b)*v k=0 := by
    have e := (congrFun ha k).symm.trans (((off i k ik).trans (off j k jk).symm).trans (congrFun hb k))
    change c k+a*v k=c k+b*v k at e
    linear_combination e
  have z := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr ab)
  have e₁ := congrFun ha k
  have e₂ := congrFun hs k
  change B i k = c k + a*v k at e₁
  change B k k = c k + s*v k at e₂
  simp [z,off i k ik] at e₁ e₂
  exact on k (e₂.trans e₁.symm)

theorem klarner_obstruction {d p : ℕ} [Fact p.Prime] (hd : 3≤d) (hp : M d<p)
    (q : Board d p) (hq : q ∉ klarner d p) :
    IsQueenIndep (obstruction q) ∧ (blockers q).card=M d ∧
      (obstruction q).card+(M d-1)=p^(d-1) ∧
      ¬∃ T, obstruction q ⊆ T ∧ IsFull T := by
  classical
  have lb : 13 ≤ M d := by
    have : 3^3 ≤ 3^d := Nat.pow_le_pow_right (by decide) hd
    have := twice_M d
    norm_num at *; omega
  have : Fact (2<p) := ⟨by omega⟩
  have nz : height q≠0 := fun e => hq (mem_klarner.mpr e)
  have num := blockers_card hp nz
  have sub : blockers q ⊆ klarner d p := fun b hb => ((mem_blockers_iff hp hq).mp hb).1
  have hf : IsFull (klarner d p) := by
    cases d with
    | zero => omega
    | succ _ => exact klarner_full hp
  have indep : IsQueenIndep (obstruction q) := by
    apply insert_indep
    · intro x hx y hy
      exact hf.1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
    · intro b hb e
      exact (mem_sdiff.mp hb).2 ((mem_blockers_iff hp hq).mpr ⟨(mem_sdiff.mp hb).1,e⟩)
  refine ⟨indep,num,?_,?_⟩
  · rw [obstruction,card_insert_of_notMem (fun h => hq (mem_sdiff.mp h).1),card_sdiff_of_subset sub]
    have := card_le_card sub
    have := hf.2
    omega
  rintro ⟨T,st,full⟩
  have qt : q∈T := st (mem_insert_self ..)
  have noB (b) (hb : b∈blockers q) : b∉T := by
    intro bt
    have e := full.1 bt qt ((mem_blockers_iff hp hq).mp hb).2
    exact hq (e ▸ sub hb)
  let Y := T \ klarner d p
  have enough : (blockers q).card ≤ Y.card := by
    have inside : T ∩ klarner d p ⊆ klarner d p \ blockers q := by
      intro b hb
      exact mem_sdiff.mpr ⟨(mem_inter.mp hb).2,fun h => noB b h (mem_inter.mp hb).1⟩
    have le := card_le_card inside
    rw [card_sdiff_of_subset sub] at le
    have eq := card_sdiff_add_card_inter T (klarner d p)
    have := card_le_card sub
    have := full.2
    have := hf.2
    change _ ≤ (T \ klarner d p).card
    omega
  have out (y) (hy : y∈Y) := (mem_sdiff.mp hy).2
  have ynz (y) (hy : y∈Y) : height y≠0 := fun h => out y hy (mem_klarner.mpr h)
  let z (y : Board d p) := height y/height q
  have zn (y) (hy : y∈Y) : z y≠0 := div_ne_zero (ynz y hy) nz
  have incl (y) (hy : y∈Y) : blockers y ⊆ blockers q := by
    intro b hb
    by_contra h
    obtain ⟨bf,al⟩ := (mem_blockers_iff hp (out y hy)).mp hb
    have e := full.1 (st (mem_insert_of_mem (mem_sdiff.mpr ⟨bf,h⟩))) (mem_sdiff.mp hy).1 al
    exact out y hy (e ▸ bf)
  have pres (y) (hy : y∈Y) : (blockers q).image (fun a => y+z y • (a-q)) = blockers q := by
    have eq : (blockers q).image (fun a => y+z y • (a-q)) = blockers y := by
      unfold blockers
      rw [image_image]
      apply image_congr
      intro b _
      funext j
      change y j+height y/height q*((q j-height q*b j)-q j)=y j-height y*b j
      field_simp [nz]; ring
    rw [eq]
    exact eq_of_subset_of_card_le (incl y hy) (by rw [num,blockers_card hp (ynz y hy)])
  have sz : ((blockers q).card : ZMod p) ≠ 0 := by
    rw [num,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp
  exact (Nat.not_lt_of_ge enough) (homothety_bound q z sz (noncollinear_blockers hd hp nz) zn pres)

end ToroidalQueens
