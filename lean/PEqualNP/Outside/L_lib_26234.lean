import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26234 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 9), (4, 7), (4, 9), (5, 6), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ a0 a1 a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ (a0 ≠ a2 ∧ a0 ≠ c 4 ∧ a0 ≠ c 5 ∧ a1 ≠ c 2 ∧ a1 ≠ c 3 ∧ a1 ≠ c 4 ∧ a1 ≠ c 5 ∧ a2 ≠ c 2 ∧ a2 ≠ c 3 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 4 ∧ c 0 ≠ c 6 ∧ c 1 ≠ c 4 ∧ c 1 ≠ c 6 ∧ c 2 ≠ c 3 ∧ c 5 ≠ c 6) := by
    intro a0 a1 a2
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide +kernel
  exact key (col 0) (col 1) (col 2) (fun i => col (i.val + 3)) ⟨h (0, 2) (by simp), h (0, 7) (by simp), h (0, 8) (by simp), h (1, 5) (by simp), h (1, 6) (by simp), h (1, 7) (by simp), h (1, 8) (by simp), h (2, 5) (by simp), h (2, 6) (by simp), h (3, 4) (by simp), h (3, 7) (by simp), h (3, 9) (by simp), h (4, 7) (by simp), h (4, 9) (by simp), h (5, 6) (by simp), h (8, 9) (by simp)⟩
