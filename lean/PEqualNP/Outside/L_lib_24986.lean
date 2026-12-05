import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24986 : (
  ∀ (r : ℕ) (o : Bool) (rules : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o rules = true →
    ∃ rest : List PEqualNP.UniformTemplate.Rule,
      (∃ a b : ℕ, rules = PEqualNP.UniformTemplate.Rule.E a b :: rest) ∨ (∃ a b : ℕ, rules = PEqualNP.UniformTemplate.Rule.eq a b :: rest) ∨
      (∃ a b : ℕ, rules = PEqualNP.UniformTemplate.Rule.lt a b :: rest) ∨ (∃ i : ℕ, rules = PEqualNP.UniformTemplate.Rule.prev i :: rest)
  ) := by
  intro r o rules h
  unfold PEqualNP.UniformTemplate.WellFormed at h
  cases rules with
  | nil => simp at h
  | cons rl rest =>
    refine ⟨rest, ?_⟩
    cases rl with
    | E a b => exact Or.inl ⟨a, b, rfl⟩
    | eq a b => exact Or.inr (Or.inl ⟨a, b, rfl⟩)
    | lt a b => exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))
    | prev i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
    | and i k => simp [PEqualNP.UniformTemplate.wfAux] at h; omega
    | or i k => simp [PEqualNP.UniformTemplate.wfAux] at h; omega
    | not i => simp [PEqualNP.UniformTemplate.wfAux] at h; omega
    | ex a i => simp [PEqualNP.UniformTemplate.wfAux] at h; omega
