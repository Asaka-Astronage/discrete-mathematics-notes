module
public import ToroidalQueens.SignedPencil
public import ToroidalQueens.FullLines

@[expose] public section
namespace ToroidalQueens
open Finset
variable {m n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem in_ray {x y : Board m n} {w : Board m n} (hw : Signed w) {s : ZMod n}
    (eq : x=y+s • w) : Aligned x y := by
  refine ⟨s,fun j => ?_⟩
  rw [eq]
  rcases hw j with h|h|h <;> simp [h,sub_eq_add_neg]

/-- At a blocked proposed point, h = M_m spends one transverse label on every
signed ray. A second proposal cannot project onto that pencil, or off it. -/
theorem critical_pencil (hm : 3 ≤ m) (hn : Odd n) {S : Finset (Board (m+1) n)} (hi : IsQueenIndep S)
    (i : Fin (m+1)) (A : Finset (Board (m+1) n))
    (horizontal : ∀ a, IsQueenIndep (slice (S∪A) i a)) (disj : Disjoint S A)
    {P} (pa : P∈A) {v : Board m n} (hv : Signed v) (blocked : drop i P∈S.image (view i (P i) v))
    {h} (hc : S.card+h=n^m) (ub : h ≤ M m) : h=M m ∧ A.card ≤ 1 := by
  classical
  let a := P i
  let p := drop i P
  let f := view i a v
  let B := (S.image f)ᶜ
  have inj := view_injective_on hi i a hv
  have size : B.card=h := by simp [B,f,card_compl,card_image_iff.mpr inj,Board,ZMod.card]; omega
  have empty (Q) (qa : Q∈A) (x) (xs : x∈slice S i (Q i)) (al : Aligned x (drop i Q)) : False := by
    have mQ : drop i Q∈slice (S∪A) i (Q i) := mem_slice.mpr (by simp [qa])
    have mx : x ∈ slice (S∪A) i (Q i) := mem_slice.mpr (mem_union_left _ (mem_slice.mp xs))
    have e := horizontal _ mx mQ al
    have sq := mem_slice.mp xs
    rw [e,plug_drop] at sq
    exact Finset.disjoint_left.mp disj sq qa
  choose t miss using fun j : DirCode m => line_meets_holes hi i a (empty P pa) v (codedDir j)
    (code_signed j) ⟨j.1,code_at j⟩
  let g (j : DirCode m) := p+t j • codedDir j
  have mem (j) : g j ∈ B := mem_compl.mpr (miss j)
  have nz (j) : t j≠0 := by intro z; apply miss j; simpa [z,p,a] using blocked
  have gi : Function.Injective g := by
    intro j l e
    exact code_separates hn (nz j) (nz l) (fun s => add_left_cancel (congrFun e s : p s+_=p s+_))
  have sub : univ.image g ⊆ B := image_subset_iff.mpr (fun j _ => mem j)
  have count : (univ.image g).card=M m := by rw [card_image_of_injective _ gi,card_univ,code_count]
  have lower := card_le_card sub
  have eq : univ.image g=B := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_⟩
  have self : f P=p := by funext j; simp [f,a,p,view,drop]
  have all (Q) (qa : Q∈A) : Q=P := by
    let u := f Q
    have test (w : Board m n) (sw : Signed w) (one : ∃ j,w j=1) :
        ∃ s : ZMod n,u+s • w∈B := by
      obtain ⟨s,hs⟩ := line_meets_holes hi i (Q i) (empty Q qa) v w sw one
      refine ⟨s,mem_compl.mpr ?_⟩
      intro h
      obtain ⟨q,qs,ee⟩ := mem_image.mp h
      apply hs
      refine mem_image.mpr ⟨q,qs,funext fun j => ?_⟩
      have e := congrFun ee j
      change q (i.succAbove j)+(a-q i)*v j=Q (i.succAbove j)+(a-Q i)*v j+s*w j at e
      change q (i.succAbove j)+(Q i-q i)*v j=Q (i.succAbove j)+s*w j
      linear_combination e
    have on : Aligned (u-p) 0 := by
      by_contra off
      obtain ⟨w,sw,one,avoid⟩ := axis_avoids_pencil hm off
      obtain ⟨s,hs⟩ := test w sw one
      obtain ⟨j,_,ej⟩ := mem_image.mp (eq.symm ▸ hs : u+s • w∈univ.image g)
      apply avoid s
      apply in_ray (code_signed j) (s := t j)
      funext l
      have e := congrFun ej l
      change p l+t j*codedDir j l=u l+s*w l at e
      change u l-p l+s*w l=0+t j*codedDir j l
      linear_combination -e
    obtain ⟨j,b,hb⟩ : ∃ j : DirCode m,∃ b : ZMod n,u=p+b • codedDir j := by
      by_cases zero : u-p=0
      · exact ⟨⟨⟨0,by omega⟩,fun _ => 0⟩,0,by simpa using sub_eq_zero.mp zero⟩
      obtain ⟨j,b,hb⟩ := pencil_code zero on
      exact ⟨j,b,by rw [←hb]; abel⟩
    let w := codedDir (n := n) j
    let L := univ.image (fun s : ZMod n => p+s • w)
    let C := S.filter fun q => f q∈L
    have lineInj : Function.Injective (fun s : ZMod n => p+s • w) := by
      intro b c e
      simpa [w,code_at] using congrFun e j.1
    have nL : L.card=n := by simp [L,card_image_of_injective _ lineInj,ZMod.card]
    have unique (x) (hx : x∈B) (xl : x∈L) : x=g j := by
      obtain ⟨k,_,rfl⟩ := mem_image.mp (eq.symm ▸ hx : x∈univ.image g)
      obtain ⟨c,_,he⟩ := mem_image.mp xl
      have heq (l) : c*codedDir j l=t k*codedDir k l :=
        add_left_cancel (congrFun he l : p l+_=p l+_)
      have cn : c≠0 := by intro z; have e := heq k.1; exact nz k (by simpa [z] using e.symm)
      exact congrArg g (code_separates hn cn (nz k) heq).symm
    have inC : L.erase (g j) ⊆ C.image f := by
      intro x h
      obtain ⟨ne,xl⟩ := mem_erase.mp h
      have occ : x∈S.image f := by
        by_contra no
        exact ne (unique x (mem_compl.mpr no) xl)
      obtain ⟨q,qs,rfl⟩ := mem_image.mp occ
      exact mem_image_of_mem _ (mem_filter.mpr ⟨qs,xl⟩)
    have gj : g j∈L := mem_image_of_mem _ (mem_univ (t j))
    have cc := card_le_card inC
    rw [card_erase_of_mem gj,nL,card_image_iff.mpr (inj.mono (filter_subset ..))] at cc
    change n-1 ≤ C.card at cc
    have align (x y : Board (m+1) n) (xt : x i=y i) (xl : f x∈L) (yl : f y∈L) :
        Aligned (drop i x) (drop i y) := by
      obtain ⟨r,_,er⟩ := mem_image.mp xl
      obtain ⟨s,_,es⟩ := mem_image.mp yl
      apply in_ray (code_signed j) (s := r-s)
      funext l
      have e := congrFun er l; have d := congrFun es l
      change p l+r*w l=x (i.succAbove l)+(a-x i)*v l at e
      change p l+s*w l=y (i.succAbove l)+(a-y i)*v l at d
      rw [xt] at e
      change x (i.succAbove l)=y (i.succAbove l)+(r-s)*w l
      linear_combination d-e
    have injTime : Set.InjOn (fun x : Board (m+1) n => x i) ↑C := by
      intro x hx y hy e
      obtain ⟨xs,xl⟩ := mem_filter.mp hx
      obtain ⟨ys,yl⟩ := mem_filter.mp hy
      apply hi xs ys
      obtain ⟨b,hb⟩ := align x y e xl yl
      exact ⟨b,(Fin.forall_iff_succAbove i).mpr ⟨Or.inl e,hb⟩⟩
    have missingTime (R) (ra : R∈A) (rl : f R∈L) : R i ∉ C.image (fun x => x i) := by
      intro h
      obtain ⟨x,hx,ex⟩ := mem_image.mp h
      obtain ⟨xs,xl⟩ := mem_filter.mp hx
      apply empty R ra (drop i x) (mem_slice.mpr (by rw [←ex,plug_drop]; exact xs))
      exact align x R ex xl rl
    have pl : f P∈L := mem_image.mpr ⟨0,mem_univ _,by simp [self]⟩
    have ql : f Q∈L := mem_image.mpr ⟨b,mem_univ _,hb.symm⟩
    have bound : (C.image (fun x => x i))ᶜ.card ≤ 1 := by
      rw [card_compl,ZMod.card,card_image_iff.mpr injTime]; omega
    have same := card_le_one.mp bound _ (mem_compl.mpr (missingTime Q qa ql)) _ (mem_compl.mpr (missingTime P pa pl))
    have both (R) (ra : R∈A) : drop i R∈slice (S∪A) i (R i) := mem_slice.mpr (by simp [ra])
    have ed := horizontal _ (both Q qa) (same ▸ both P pa) (align Q P same ql pl)
    rw [←plug_drop i Q,ed,same,plug_drop]
  exact card_le_one.mpr fun x hx y hy => (all x hx).trans (all y hy).symm

end ToroidalQueens
