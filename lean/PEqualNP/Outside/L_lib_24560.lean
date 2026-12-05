import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24560 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ b : Fin n → Bool,
      2 * (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card ≤
      3 * (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true ∧ b p.1 ≠ b p.2).card
  ) := by
  intro n adj ⟨c, hc⟩
  have key : ∀ p : Fin n × Fin n,
      ((if (adj p.1 p.2 = true ∧ decide (c p.1 = 0) ≠ decide (c p.2 = 0)) then 1 else 0) +
       (if (adj p.1 p.2 = true ∧ decide (c p.1 = 1) ≠ decide (c p.2 = 1)) then 1 else 0) +
       (if (adj p.1 p.2 = true ∧ decide (c p.1 = 2) ≠ decide (c p.2 = 2)) then 1 else 0) : ℕ) =
      2 * (if adj p.1 p.2 = true then 1 else 0) := by
    intro p
    by_cases h : adj p.1 p.2 = true
    · have hne := hc _ _ h
      simp only [h, true_and, ite_true]
      generalize c p.1 = a at hne
      generalize c p.2 = b at hne
      revert a b; decide
    · simp [h]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n × Fin n))) rfl (fun p _ => key p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [← Finset.card_filter] at hsum
  by_contra hcon
  push Not at hcon
  have h0 := hcon (fun v => decide (c v = 0))
  have h1 := hcon (fun v => decide (c v = 1))
  have h2 := hcon (fun v => decide (c v = 2))
  omega
