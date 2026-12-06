import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26452 : (
  let N : List (List ℕ) := [[2, 4, 5], [2, 3], [3, 4, 5], [0, 5], [1, 5], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => if i % 2 = 0 then 0 else 5,
    fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 4, by simp, by simp, ?_, ?_⟩
  · intro i
    constructor
    · obtain h | h : i % 2 = 0 ∨ i % 2 = 1 := by omega
      · have h' : (i + 1) % 2 = 1 := by omega
        simp [h, h', N]
      · have h' : (i + 1) % 2 = 0 := by omega
        simp [h, h', N]
    · obtain h | h | h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      · have h' : (i + 1) % 3 = 1 := by omega
        simp [h, h', N]
      · have h' : (i + 1) % 3 = 2 := by omega
        simp [h, h', N]
      · have h' : (i + 1) % 3 = 0 := by omega
        simp [h, h', N]
  · intro i j
    simp only []
    split_ifs <;> simp
