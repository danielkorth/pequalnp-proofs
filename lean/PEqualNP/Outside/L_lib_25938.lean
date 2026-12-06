import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25938 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c
  ) := by
  intro Cl hCl
  subst hCl
  refine ⟨fun v => [true, true, false, false, true, true, false, false, false, true, false, true, false, true, true, true, true].getD v false, ?_⟩
  decide
