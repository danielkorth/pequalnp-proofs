import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26162_aux

theorem naeL_congr (F : List (List ℕ)) (A B : ℕ → Bool) (c : ℕ)
    (h : ∀ p, p < (F.getD c []).length → A ((F.getD c []).getD p 0 / 2) = B ((F.getD c []).getD p 0 / 2)) :
    (∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))) →
    (∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (B ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (B ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))) := by
  rintro ⟨p, hp, q, hq, hne⟩
  exact ⟨p, hp, q, hq, by rw [← h p hp, ← h q hq]; exact hne⟩

end PEqualNP.Outside.L_lib_26162_aux

open PEqualNP.Outside.L_lib_26162_aux in
theorem PEqualNP.Outside.L_lib_26162 : (
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let F : List (List ℕ) := [[0, 5], [2, 5, 9], [4, 7], [6, 5], [8, 11], [10, 8, 5]]
  let G : List (List ℕ) := [[0, 5], [2, 5, 9], [4, 7], [6, 5], [8, 11], [10, 9, 5]]
  (∃ A : ℕ → Bool, ∀ c : ℕ, c < 6 → naeL F A c) ∧
  (∀ A : ℕ → Bool, (∀ c : ℕ, c < 6 → naeL F A c) → A 0 = A 1) ∧
  (∃ A : ℕ → Bool, (∀ c : ℕ, c < 6 → naeL G A c) ∧ A 0 ≠ A 1)
  ) := by
  intro naeL F G
  refine ⟨⟨fun v => [false, false, false, false, false, false].getD v false, by decide⟩, ?_,
    ⟨fun v => [false, true, false, false, true, true].getD v false, by decide, by decide⟩⟩
  intro A hA
  have key : ∀ b : Fin 6 → Bool,
      (∀ c : ℕ, c < 6 → naeL F (fun v => if h : v < 6 then b ⟨v, h⟩ else false) c) → b 0 = b 1 := by
    decide
  apply key (fun i => A i.val)
  intro c hc
  exact naeL_congr F A (fun v => if h : v < 6 then A (⟨v, h⟩ : Fin 6).val else false) c
    (by intro p hp; simp only [F] at hp ⊢; interval_cases c <;> simp at hp <;> interval_cases p <;> rfl) (hA c hc)
