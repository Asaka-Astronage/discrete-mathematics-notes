module
public import ToroidalQueens.Slices

@[expose] public section
namespace ToroidalQueens
variable {k n : ℕ}

def Signed {d} (v : Board d n) := ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1

abbrev RayIndex (k : ℕ) := Fin 4 × (Fin k → Bool)

def ray (j : RayIndex k) : Board (k+2) n :=
  Fin.cons (![1,0,1,1] j.1) (Fin.cons (![0,1,1,-1] j.1)
    (fun i => if j.2 i then 1 else 0))

theorem ray_signed (j : RayIndex k) : Signed (ray (n := n) j) := by
  rcases j with ⟨j,b⟩
  intro i
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun s => ?_) l) i
  · fin_cases j <;> simp [ray]
  · fin_cases j <;> simp [ray]
  · simp only [ray,Fin.cons_succ]
    split <;> simp

theorem ray_has_one (j : RayIndex k) : ∃ i, ray (n := n) j i = 1 := by
  rcases j with ⟨j,b⟩
  fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩

theorem ray_separation (hn : Odd n) {j l : RayIndex k} {s t : ZMod n} (hs : s ≠ 0)
    (eq : ∀ i, s*ray j i = t*ray l i) : j = l := by
  rcases j with ⟨j,b⟩
  rcases l with ⟨l,c⟩
  have a := eq 0
  have d := eq (Fin.succ 0)
  have ne := ZMod.ne_neg_self hn hs
  have base : j=l ∧ s=t := by
    clear eq
    fin_cases j <;> fin_cases l <;> simp [ray] at a d <;> grind
  obtain ⟨rfl,rfl⟩ := base
  congr 1
  funext i
  have q := eq i.succ.succ
  simp only [ray, Fin.cons_succ] at q
  cases e : b i <;> cases f : c i <;> simp_all

end ToroidalQueens
