module
public import ToroidalQueens.Klarner

@[expose] public section
namespace ToroidalQueens
open Finset
variable {p d : ℕ} [Fact p.Prime]

noncomputable def normalise (v : Board d p) := (height v)⁻¹ • v

noncomputable def normals (d p : ℕ) [Fact p.Prime] := (directions d p).image normalise

private theorem neg_dir {v : Board d p} (hv : IsQueenDirection v) : IsQueenDirection (-v) := by
  refine ⟨neg_ne_zero.mpr hv.1,fun i => ?_⟩
  rcases hv.2 i with e|e|e <;> simp [e]

private theorem norm_neg (v : Board d p) : normalise (-v) = normalise v := by
  have h : height (-v) = -height v := by simp [height,Finset.sum_neg_distrib]
  simp [normalise,h]

theorem normalise_eq (hp : M d<p) {v w : Board d p} (hv : IsQueenDirection v)
    (hw : IsQueenDirection w) : normalise v = normalise w ↔ v=w ∨ v= -w := by
  constructor
  · intro e
    let c := height v*(height w)⁻¹
    have cne : c ≠ 0 := mul_ne_zero (height_ne_zero hp hv) (inv_ne_zero (height_ne_zero hp hw))
    have eq : v=c • w := by
      simpa [normalise,smul_smul,c,height_ne_zero hp hv] using congrArg (fun z : Board d p => height v • z) e
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw.1
    have z : v i=c*w i := congrFun eq i
    have cs : c=1 ∨ c= -1 := by
      rcases (hw.2 i).resolve_left hi with u|u <;> rcases hv.2 i with b|b|b <;> simp_all
      right; linear_combination -b
    rcases cs with u|u <;> simp_all
  · rintro (rfl|rfl)
    · rfl
    · exact norm_neg _

theorem normals_card (hp : M d<p) [Fact (2<p)] : (normals d p).card=M d := by
  classical
  let D := directions d p
  have f (u) (hu : u∈normals d p) : (D.filter fun v => normalise v=u).card = 2 := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    have dir := mem_directions.mp hw
    have eq : (D.filter fun v => normalise v=normalise w) = {w,-w} := by
      ext v
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hv,he⟩
        exact (normalise_eq hp (mem_directions.mp hv) dir).mp he
      · rintro (rfl|rfl)
        · exact ⟨hw,rfl⟩
        · exact ⟨mem_directions.mpr (neg_dir dir),norm_neg _⟩
    have odd := (Fact.out : Nat.Prime p).odd_of_ne_two (by have := Fact.out (p := 2<p); omega)
    obtain ⟨i,ne⟩ : ∃ i, w i≠0 := by simpa [funext_iff] using dir.1
    rw [eq,card_pair (fun h => ZMod.ne_neg_self odd ne (congrFun h i))]
  have e := Finset.card_eq_sum_card_fiberwise (s := D) (t := normals d p)
    (f := normalise) (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [Finset.sum_congr rfl f] at e
  simp only [D,directions_card,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have := twice_M d
  omega

def axis (i : Fin d) : Board d p := fun j => if j=i then 1 else 0

theorem axis_dir (i : Fin d) : IsQueenDirection (axis (p := p) i) := by
  refine ⟨fun e => ?_, ?_⟩
  · simpa [axis] using congrFun e i
  · intro j; by_cases h : j=i <;> simp [axis,h]

@[simp] theorem height_axis (i : Fin d) : height (axis (p := p) i) = 2^i.val := by
  simp [axis,height]

noncomputable def klarner (d p : ℕ) [Fact p.Prime] : Finset (Board d p) :=
  univ.filter fun x => height x=0

@[simp] theorem mem_klarner {x : Board d p} : x ∈ klarner d p ↔ height x=0 := by simp [klarner]

theorem klarner_indep (hp : M d<p) : IsQueenIndep (klarner d p) := by
  intro x hx y hy h
  rcases aligned_iff_line.mp h with eq|⟨v,hv,t,ht⟩
  · exact eq
  · have eq : x=y+t • v := funext ht
    have he := mem_klarner.mp hx
    rw [eq,height_add,height_smul,mem_klarner.mp hy,zero_add] at he
    have := (mul_eq_zero.mp he).resolve_right (height_ne_zero hp hv)
    simpa [this] using eq

theorem klarner_full {k : ℕ} (hp : M (k+1)<p) : IsFull (klarner (k+1) p) := by
  classical
  have hi := klarner_indep hp
  refine ⟨hi,?_⟩
  let i : Fin (k+1) := 0
  have eq : (klarner (k+1) p).image (drop i) = univ := by
    apply Finset.eq_univ_of_forall
    intro x
    let P := plug i 0 x
    refine Finset.mem_image.mpr ⟨P-height P • axis i,?_,?_⟩
    · simp [height_sub,height_smul,i]
    · funext j
      simp [drop,P,axis,Fin.succAbove_ne]
  rw [←Finset.card_image_iff.mpr (drop_injOn hi i),eq]
  simp [Board,ZMod.card]

end ToroidalQueens
