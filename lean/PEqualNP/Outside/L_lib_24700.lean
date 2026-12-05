import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24700 : (
  ∀ (n r m j k : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
    PEqualNP.UniformTemplate.iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (PEqualNP.UniformTemplate.iter n r m rules k s) ∧
    PEqualNP.UniformTemplate.iter n r m rules (j + k) s = PEqualNP.UniformTemplate.iter n r m rules k (PEqualNP.UniformTemplate.iter n r m rules j s)
  ) := by
  have h1 : ∀ (n r m k : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
      PEqualNP.UniformTemplate.iter n r m rules (k + 1) s =
        PEqualNP.UniformTemplate.round n r m rules (PEqualNP.UniformTemplate.iter n r m rules k s) := by
    intro n r m k rules
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; exact ih _
  have h2 : ∀ (n r m j k : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
      PEqualNP.UniformTemplate.iter n r m rules (j + k) s =
        PEqualNP.UniformTemplate.iter n r m rules k (PEqualNP.UniformTemplate.iter n r m rules j s) := by
    intro n r m j k rules
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; rw [← Nat.add_assoc, h1, ih, h1]
  intro n r m j k rules s
  exact ⟨h1 n r m k rules s, h2 n r m j k rules s⟩
