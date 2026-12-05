import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_426 : (
  2 ^ 281 ≤ 7538306896479938369717335502849696221544409799750818622579174598582296425203890977254 ∧
    185 < 1746 ∧
    40 * (40 - 1) ≤ 1746 - 185 ∧
    2 ^ 520 ≤ ((2 ^ 61 - 1) / (16 * 1746 * 40 ^ 4 * (Nat.log 2 (2 ^ 61 - 1) + 1) ^ 2)) ^ 40
  ) := by
  have h : Nat.log 2 (2 ^ 61 - 1) = 60 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  rw [h]
  decide +kernel
