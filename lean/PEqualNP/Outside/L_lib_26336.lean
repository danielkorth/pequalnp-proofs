import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26336_aux

def P (a0 a1 a2 : Fin 3) (c : Fin 7 → Fin 3) : Prop := a0 ≠ c 1 ∧ a0 ≠ c 2 ∧ a0 ≠ c 6 ∧ a1 ≠ c 2 ∧ a1 ≠ c 3 ∧ a1 ≠ c 6 ∧ a2 ≠ c 3 ∧ a2 ≠ c 4 ∧ a2 ≠ c 6 ∧ c 0 ≠ c 4 ∧ c 0 ≠ c 5 ∧ c 0 ≠ c 6 ∧ c 1 ≠ c 5 ∧ c 1 ≠ c 6 ∧ c 2 ≠ c 6 ∧ c 3 ≠ c 6 ∧ c 4 ≠ c 6 ∧ c 5 ≠ c 6

theorem k00 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 0 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k01 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 1 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k02 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 0 2 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k10 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 0 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k11 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 1 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k12 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 1 2 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k20 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 0 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k21 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 1 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem k22 : ∀ a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P 2 2 a2 c := by
  intro a2
  fin_cases a2 <;> unfold P <;> decide +kernel

theorem key : ∀ a0 a1 a2 : Fin 3, ∀ c : Fin 7 → Fin 3, ¬ P a0 a1 a2 c := by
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

end PEqualNP.Outside.L_lib_26336_aux

open PEqualNP.Outside.L_lib_26336_aux in
theorem PEqualNP.Outside.L_lib_26336 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (0, 9), (1, 5), (1, 6), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact key (col 0) (col 1) (col 2) (fun i => col (i.val + 3)) ⟨h (0, 4) (by simp), h (0, 5) (by simp), h (0, 9) (by simp), h (1, 5) (by simp), h (1, 6) (by simp), h (1, 9) (by simp), h (2, 6) (by simp), h (2, 7) (by simp), h (2, 9) (by simp), h (3, 7) (by simp), h (3, 8) (by simp), h (3, 9) (by simp), h (4, 8) (by simp), h (4, 9) (by simp), h (5, 9) (by simp), h (6, 9) (by simp), h (7, 9) (by simp), h (8, 9) (by simp)⟩
