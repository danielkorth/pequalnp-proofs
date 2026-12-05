import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25367 : (
  ∀ (nb ne j0 : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
    (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) → j0 < ne →
    let L := 2 * ne
    let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
      (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
      (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
      (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
      (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
        (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
         ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
    let tog : ℕ → ℕ → ℕ := fun p e => if e / p % 2 = 0 then e + p else e - p
    let fl : ℕ → ℕ := fun x =>
      if x < L then (if x / 2 = j0 then (if x % 2 = 0 then x + 1 else x - 1) else x)
      else L + (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = j0 then tog 1 (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L) else (if inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = j0 then tog 2 (x - L) else x - L))
    ∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb →
      (A c x y ↔ A (fun v => c v + (if inc v 0 = j0 then 1 else 0) + (if inc v 1 = j0 then 1 else 0) + (if inc v 2 = j0 then 1 else 0) + (if inc v 3 = j0 then 1 else 0)) (fl x) (fl y))
  ) := by
  intro nb ne j0 inc c hinc hj0 L A tog fl x y hx hy
  have hL : L = 2 * ne := rfl
  have litF : ∀ z, z < L → fl z < L ∧ fl z / 2 = z / 2 ∧
      fl z % 2 = (if z / 2 = j0 then 1 - z % 2 else z % 2) := by
    intro z hz
    simp only [fl, hz, ↓reduceIte]
    split_ifs <;> omega
  have extF : ∀ z, L ≤ z → L ≤ fl z ∧ (fl z - L) / 8 = (z - L) / 8 ∧ (fl z - L) / 4 % 2 = (z - L) / 4 % 2 ∧
      (fl z - L) / 2 % 2 = (if inc ((z - L) / 8) (2 * ((z - L) / 4 % 2)) = j0 then 1 - (z - L) / 2 % 2 else (z - L) / 2 % 2) ∧
      (fl z - L) % 2 = (if inc ((z - L) / 8) (2 * ((z - L) / 4 % 2) + 1) = j0 then 1 - (z - L) % 2 else (z - L) % 2) := by
    intro z hz
    simp only [fl, tog, show ¬ z < L by omega, ↓reduceIte]
    split_ifs <;> omega
  by_cases hxL : x < L <;> by_cases hyL : y < L
  · obtain ⟨a1, a2, a3⟩ := litF x hxL
    obtain ⟨b1, b2, b3⟩ := litF y hyL
    simp only [A, hxL, hyL, a1, b1, true_and, not_le.mpr hxL, not_le.mpr hyL, not_le.mpr a1, not_le.mpr b1,
      false_and, and_false, or_false]
    split_ifs at a3 b3 <;> omega
  · have hLy : L ≤ y := by omega
    obtain ⟨a1, a2, a3⟩ := litF x hxL
    obtain ⟨b1, b2, b3, b4, b5⟩ := extF y hLy
    simp only [A, hxL, hyL, a1, hLy, b1, true_and, not_le.mpr hxL, not_le.mpr a1, not_lt.mpr b1,
      false_and, and_false, or_false, false_or, b2, b3, b4, b5, a2, a3]
    have : (y - L) / 8 < nb := by omega
    split_ifs <;> omega
  · have hLx : L ≤ x := by omega
    obtain ⟨a1, a2, a3⟩ := litF y hyL
    obtain ⟨b1, b2, b3, b4, b5⟩ := extF x hLx
    simp only [A, hxL, hyL, a1, hLx, b1, true_and, not_le.mpr hyL, not_le.mpr a1, not_lt.mpr b1,
      false_and, and_false, or_false, false_or, b2, b3, b4, b5, a2, a3]
    have : (x - L) / 8 < nb := by omega
    split_ifs <;> omega
  · have hLx : L ≤ x := by omega
    have hLy : L ≤ y := by omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := extF x hLx
    obtain ⟨b1, b2, b3, b4, b5⟩ := extF y hLy
    simp only [A, hxL, hyL, hLx, hLy, a1, b1, true_and, not_lt.mpr a1, not_lt.mpr b1,
      false_and, and_false, false_or, a2, a3, a4, a5, b2, b3, b4, b5]
    have hvx : (x - L) / 8 < nb := by omega
    have hhx : (x - L) / 4 % 2 < 2 := by omega
    have hax : (x - L) / 2 % 2 < 2 := by omega
    have hbx : (x - L) % 2 < 2 := by omega
    have hhy : (y - L) / 4 % 2 < 2 := by omega
    have hay : (y - L) / 2 % 2 < 2 := by omega
    have hby : (y - L) % 2 < 2 := by omega
    generalize (x - L) / 8 = vx at *
    generalize (y - L) / 8 = vy at *
    generalize (x - L) / 4 % 2 = sx at *
    generalize (y - L) / 4 % 2 = sy at *
    generalize (x - L) / 2 % 2 = ax at *
    generalize (y - L) / 2 % 2 = ay at *
    generalize (x - L) % 2 = bx at *
    generalize (y - L) % 2 = by' at *
    by_cases hv : vx = vy
    · subst hv
      clear * - hvx hhx hhy hax hay hbx hby
      rcases (show sx = 0 ∨ sx = 1 by omega) with rfl | rfl <;>
      rcases (show sy = 0 ∨ sy = 1 by omega) with rfl | rfl <;>
      simp only [mul_zero, mul_one, zero_add, Nat.reduceAdd, true_and, hvx, ne_eq, Nat.reduceEqDiff,
        not_true_eq_false, not_false_eq_true, false_and, or_false, false_or] <;>
      split_ifs <;> omega
    · simp only [hv, false_and, iff_self]
