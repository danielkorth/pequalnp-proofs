import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26199_aux

def P (a0 a1 a2 a3 : Fin 3) (c : Fin 7 → Fin 3) : Prop := a0 ≠ a1 ∧ a0 ≠ c 0 ∧ a0 ≠ c 2 ∧ a0 ≠ c 5 ∧ a1 ≠ a2 ∧ a1 ≠ c 1 ∧ a1 ≠ c 3 ∧ a2 ≠ a3 ∧ a2 ≠ c 2 ∧ a2 ≠ c 4 ∧ a3 ≠ c 0 ∧ a3 ≠ c 3 ∧ a3 ≠ c 5 ∧ c 0 ≠ c 1 ∧ c 0 ≠ c 4 ∧ c 1 ≠ c 6 ∧ c 2 ≠ c 6 ∧ c 3 ≠ c 6 ∧ c 4 ≠ c 6 ∧ c 5 ≠ c 6

theorem k00 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 0 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k01 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 1 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k02 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 2 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k10 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 0 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k11 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 1 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k12 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 2 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k20 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 0 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k21 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 1 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem k22 : ∀ a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 2 a2 a3 c := by
  intro a2 a3
  fin_cases a2 <;> fin_cases a3 <;> unfold P <;> decide +kernel

theorem key : ∀ a0 a1 a2 a3 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P a0 a1 a2 a3 c := by
  intro a0 a1
  fin_cases a0 <;> fin_cases a1
  · exact k00
  · exact k01
  · exact k02
  · exact k10
  · exact k11
  · exact k12
  · exact k20
  · exact k21
  · exact k22

end PEqualNP.Outside.L_lib_26199_aux

open PEqualNP.Outside.L_lib_26199_aux in
theorem PEqualNP.Outside.L_lib_26199 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact key (col 0) (col 1) (col 2) (col 3) (fun i => col (i.val + 4)) ⟨h (0, 1) (by simp), h (0, 4) (by simp), h (0, 6) (by simp), h (0, 9) (by simp), h (1, 2) (by simp), h (1, 5) (by simp), h (1, 7) (by simp), h (2, 3) (by simp), h (2, 6) (by simp), h (2, 8) (by simp), h (3, 4) (by simp), h (3, 7) (by simp), h (3, 9) (by simp), h (4, 5) (by simp), h (4, 8) (by simp), h (5, 10) (by simp), h (6, 10) (by simp), h (7, 10) (by simp), h (8, 10) (by simp), h (9, 10) (by simp)⟩
