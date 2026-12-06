import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25985 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 2, 20], [18, 8, 4], [22, 24, 14], [22, 12, 8], [18, 14, 10], [2, 8, 16], [4, 10, 12], [0, 24, 8], [4, 20, 6], [4, 16, 22], [8, 14, 20], [10, 16, 24], [20, 16, 0]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    minl Cl
  ) := by
  intro Cl hCl
  subst hCl
  intro naeL minl c hc
  refine ⟨fun v => (([[false, false, false, false, true, false, true, false, true, true, true, false, true], [false, false, true, false, false, false, true, false, true, true, true, false, true], [false, false, true, false, true, true, false, false, false, false, true, false, true], [false, false, true, false, true, false, false, true, true, false, false, false, false], [false, false, true, false, true, false, false, false, true, true, false, false, true], [false, false, true, false, true, true, false, false, true, false, true, false, false], [false, false, true, true, false, false, false, true, true, true, false, false, true], [false, false, true, false, true, false, false, false, true, false, true, false, true], [false, true, false, false, true, true, false, false, true, false, true, true, false], [false, false, true, false, true, true, true, false, false, false, true, false, true], [false, true, true, false, false, true, false, true, false, false, true, true, false], [false, false, true, true, false, false, true, false, true, true, true, false, true], [false, false, true, false, true, true, false, false, true, false, true, true, false], [false, false, true, false, true, false, false, true, false, false, true, false, true], [false, false, true, false, true, true, false, false, true, false, true, false, true], [false, true, true, false, true, false, false, true, false, false, false, false, true]] : List (List Bool)).getD c []).getD v false, ?_⟩
  revert c
  decide
