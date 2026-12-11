module
public import ToroidalQueens.PlaneCounts

@[expose] public section
namespace ToroidalQueens
open Finset

def SingleAt {β : Type*} (f : Fin 4 → β) (i : Fin 4) := ∀ j, f j=f i → j=i

private def parts : Fin 15 → Fin 4 → Fin 4 := ![![0,0,0,0],![0,0,0,3],![0,0,2,0],![0,0,2,2],![0,0,2,3],![0,1,0,0],![0,1,0,1],![0,1,0,3],![0,1,1,0],![0,1,1,1],![0,1,1,3],![0,1,2,0],![0,1,2,1],![0,1,2,2],![0,1,2,3]]

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 20000 in
private theorem classifyParts : ∀ f : Fin 4 → Fin 4, (∀ i, f i ≤ i ∧ f (f i)=f i) →
    ∃ k : Fin 15, ∀ i,f i=parts k i := by decide +kernel

private theorem encode {β : Type*} (f : Fin 4 → β) :
    ∃ k : Fin 15, ∀ i j,f i=f j ↔ parts k i=parts k j := by
  classical
  let fiber (i : Fin 4) := Finset.univ.filter fun j => f j=f i
  have mem (i) : i∈fiber i := by simp [fiber]
  let g (i) := (fiber i).min' ⟨i,mem i⟩
  have fg (i) : f (g i)=f i := (mem_filter.mp ((fiber i).min'_mem _)).2
  have geq {i j} (h : f i=f j) : g i=g j := by
    have e : fiber i=fiber j := by simp [fiber,h]
    dsimp only [g]
    congr 1
  obtain ⟨k,hk⟩ := classifyParts g (fun i => ⟨min'_le _ _ (mem i),geq (fg i)⟩)
  refine ⟨k,fun i j => ?_⟩
  rw [←hk,←hk]
  exact ⟨geq,fun h => (fg i).symm.trans ((congrArg f h).trans (fg j))⟩

private def simplePair (a b : Fin 4 → Fin 4) := ∀ i j,a i=a j → b i=b j → i=j

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 20000 in
private theorem rectangleCheck : ∀ A B : Fin 15, simplePair (parts A) (parts B) →
    (∀ i,¬SingleAt (parts A) i) → (∀ i,¬SingleAt (parts B) i) →
    ∃ j : Fin 4, ∃ k : Fin 4, ∃ l : Fin 4,
      (∀ i : Fin 4,i=0 ∨ i=j ∨ i=k ∨ i=l) ∧
      parts A 0=parts A j ∧ parts B 0=parts B k ∧
      parts A k=parts A l ∧ parts B j=parts B l ∧
      parts A 0≠parts A k ∧ parts B 0≠parts B j := by
  unfold simplePair SingleAt
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 20000 in
private theorem singleCheck : ∀ A B : Fin 15, simplePair (parts A) (parts B) →
    (∀ i,SingleAt (parts A) i ↔ SingleAt (parts B) i) → (∃ i,SingleAt (parts A) i) →
    ∀ i,SingleAt (parts A) i := by
  unfold simplePair SingleAt
  decide +kernel

theorem matching_singletons {β γ : Type*} (x : Fin 4 → β) (y : Fin 4 → γ)
    (pair : ∀ i j,x i=x j → y i=y j → i=j)
    (both : ∀ i,SingleAt x i ↔ SingleAt y i) (one : ∃ i,SingleAt x i) :
    ∀ i,SingleAt x i := by
  obtain ⟨a,ha⟩ := encode x
  obtain ⟨b,hb⟩ := encode y
  have A (i) : SingleAt x i ↔ SingleAt (parts a) i := by simp only [SingleAt,←ha]
  have B (i) : SingleAt y i ↔ SingleAt (parts b) i := by simp only [SingleAt,←hb]
  have e := singleCheck a b (fun i j h k => pair i j ((ha ..).mpr h) ((hb ..).mpr k))
    (fun i => (A i).symm.trans ((both i).trans (B i))) (one.imp fun i h => (A i).mp h)
  exact fun i => (A i).mpr (e i)

theorem rectangle_singleton {n : ℕ} (hn : Odd n) (x y : Fin 4 → ZMod n)
    (pair : ∀ i j,x i=x j → y i=y j → i=j) :
    (∃ i, SingleAt x i) ∨ (∃ i, SingleAt y i) ∨ (∃ i,SingleAt (fun l => x l+y l) i) := by
  classical
  by_cases sx : ∃ i,SingleAt x i
  · exact Or.inl sx
  by_cases sy : ∃ i,SingleAt y i
  · exact Or.inr (Or.inl sy)
  obtain ⟨a,ha⟩ := encode x
  obtain ⟨b,hb⟩ := encode y
  obtain ⟨j,k,l,cover,e₁,e₂,e₃,e₄,nx,ny⟩ := rectangleCheck a b
    (fun i j h k => pair i j ((ha ..).mpr h) ((hb ..).mpr k))
    (fun i h => sx ⟨i,fun j eq => h j ((ha ..).mp eq)⟩)
    (fun i h => sy ⟨i,fun j eq => h j ((hb ..).mp eq)⟩)
  simp only [ne_eq,←ha,←hb] at e₁ e₂ e₃ e₄ nx ny
  right; right
  by_cases diag : x l+y l=x 0+y 0
  · refine ⟨j,fun i e => ?_⟩
    rcases cover i with rfl|rfl|rfl|rfl
    · exfalso; apply ny; linear_combination e-e₁
    · rfl
    · exfalso
      apply nx
      have : (x 0-x i)+(x 0-x i)=0 := by linear_combination -e - diag + e₁ - e₂ - e₃ - e₄
      exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).mp this)
    · exfalso; apply nx
      linear_combination -e + e₁ - e₃ - e₄
  · refine ⟨0,fun i e => ?_⟩
    rcases cover i with rfl|rfl|rfl|rfl
    · rfl
    · exfalso; apply ny; linear_combination -e - e₁
    · exfalso; apply nx; linear_combination -e - e₂
    · exact (diag e).elim

end ToroidalQueens
