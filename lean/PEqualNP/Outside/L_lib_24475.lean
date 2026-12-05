import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24475 : (∀ (r : ℝ) (x n : ℕ), 0 ≤ r → r ≤ 1 / 2 → ∑ y ∈ Finset.Icc x n, r ^ y ≤ 2 * r ^ x) := by
  intro r x n h0 h1
  have hr1 : r < 1 := by linarith
  have hIcc : Finset.Icc x n = Finset.Ico x (n + 1) := by
    ext y; simp
  rw [hIcc]
  have h := geom_sum_Ico_le_of_lt_one (m := x) (n := n + 1) h0 hr1
  have hpos : 0 < 1 - r := by linarith
  have hx : 0 ≤ r ^ x := pow_nonneg h0 x
  have : r ^ x / (1 - r) ≤ 2 * r ^ x := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith
