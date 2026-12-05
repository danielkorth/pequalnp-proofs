import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24479 : (
  ∀ (n y : ℕ) (p : ℝ), 0 < p → p < 1 → 1 ≤ y → y ≤ n →
    (n.choose y : ℝ) * p ^ (((n : ℝ) - y) / 2) ≤ (2 / (Real.sqrt p * Real.log (1 / p))) ^ y
  ) := by
  intro n y p hp hp1 _ _
  have ha0 : Real.log p < 0 := Real.log_neg hp hp1
  set a := Real.log p with ha
  have hb : 0 < -a := by linarith
  have hL : Real.log (1 / p) = -a := by rw [one_div, Real.log_inv]
  have hs : Real.sqrt p = Real.exp (a / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← ha]; ring_nf
  have hrp : p ^ (((n : ℝ) - y) / 2) = Real.exp (a * (n / 2)) * Real.exp (-a / 2) ^ y := by
    rw [Real.rpow_def_of_pos hp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hL, hs, hrp]
  set t := -a * n / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have key : t ^ y / (y.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht0 y
  have hch : (n.choose y : ℝ) ≤ (n : ℝ) ^ y / y.factorial := Nat.choose_le_pow_div y n
  have hn : (n : ℝ) ^ y = (2 / (-a)) ^ y * t ^ y := by
    rw [← mul_pow]; congr 1; rw [ht]; field_simp [ha0.ne]
  have he : Real.exp (a * (n / 2)) = Real.exp (-t) := by congr 1; rw [ht]; ring
  have hRHS : (2 / (Real.exp (a / 2) * -a)) ^ y = (2 / (-a)) ^ y * Real.exp (-a / 2) ^ y := by
    rw [← mul_pow]; congr 1; rw [neg_div, Real.exp_neg]; field_simp
  rw [hRHS, he]
  have hk : t ^ y / (y.factorial : ℝ) * Real.exp (-t) ≤ 1 := by
    calc t ^ y / (y.factorial : ℝ) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  calc (n.choose y : ℝ) * (Real.exp (-t) * Real.exp (-a / 2) ^ y)
      ≤ ((n : ℝ) ^ y / y.factorial) * (Real.exp (-t) * Real.exp (-a / 2) ^ y) := by gcongr
    _ = (2 / (-a)) ^ y * Real.exp (-a / 2) ^ y * (t ^ y / (y.factorial : ℝ) * Real.exp (-t)) := by
        rw [hn]; ring
    _ ≤ (2 / (-a)) ^ y * Real.exp (-a / 2) ^ y * 1 := by gcongr
    _ = (2 / (-a)) ^ y * Real.exp (-a / 2) ^ y := mul_one _
