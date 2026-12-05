import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25314 : (
  ∀ (n1 n2 m : ℕ) (adj1 e : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m) (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    let J : (Fin n1 → Fin n1 → Bool) → Fin m → Fin m → Prop := fun G a b =>
      (∃ u v : Fin n1, G u v = true ∧ ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b) ∨
      (∃ u v : Fin n2, adj2 u v = true ∧ ¬ (u = x2 ∧ v = y2) ∧ ¬ (u = y2 ∧ v = x2) ∧ f2 u = a ∧ f2 v = b) ∨
      (a = f1 y1 ∧ b = f2 y2) ∨ (a = f2 y2 ∧ b = f1 y1)
    ∀ a b : Fin m, J (fun u v => adj1 u v || e u v) a b ↔
      (J adj1 a b ∨ ∃ u v : Fin n1, e u v = true ∧ ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b)
  ) := by
  intro n1 n2 m adj1 e adj2 f1 f2 x1 y1 x2 y2 J a b
  simp only [J, Bool.or_eq_true]
  constructor
  · rintro (⟨u, v, h | h, h1, h2, h3, h4⟩ | h | h | h)
    · exact Or.inl (Or.inl ⟨u, v, h, h1, h2, h3, h4⟩)
    · exact Or.inr ⟨u, v, h, h1, h2, h3, h4⟩
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · rintro ((⟨u, v, h, h1, h2, h3, h4⟩ | h | h | h) | ⟨u, v, h, h1, h2, h3, h4⟩)
    · exact Or.inl ⟨u, v, Or.inl h, h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl ⟨u, v, Or.inr h, h1, h2, h3, h4⟩
