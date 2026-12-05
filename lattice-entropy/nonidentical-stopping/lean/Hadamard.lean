import Mathlib
/-- (★) の土台：和と差の写像は単射で、和と差は同じ偶奇。 -/
theorem hadamard_inj : Function.Injective (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp only [Prod.mk.injEq] at h
  have h1 : a + b = c + d := h.1
  have h2 : a - b = c - d := h.2
  have ha : a = c := by omega
  have hb : b = d := by omega
  simp [ha, hb]

theorem hadamard_parity (a b : ℤ) : (a + b) % 2 = (a - b) % 2 := by
  omega

#print axioms hadamard_inj
#print axioms hadamard_parity
