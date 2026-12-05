import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_431 : (
  ∀ d q : ℕ, 3 ≤ d → 2 ≤ q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1)
  ) := by
  intro d q hd hq
  dsimp only
  generalize Nat.log 2 q = a
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  have h1 : 4 * (e + 3) - 1 - 1 = 4 * e + 10 := by omega
  have h2 : 4 * (e + 3) - 1 - 2 = 4 * e + 9 := by omega
  have h3 : 2 * (e + 3) - 1 = 2 * e + 5 := by omega
  have h4 : 4 * (e + 3) - 3 = 4 * e + 9 := by omega
  rw [h1, h2, h3, h4]
  obtain ⟨r', hr'⟩ : ∃ r', 3 * (e + 3) * (a + 1) = r' + 1 :=
    ⟨3 * (e + 3) * (a + 1) - 1, by have : 0 < 3 * (e + 3) * (a + 1) := by positivity
                                   omega⟩
  rw [hr', Nat.add_sub_cancel]
  set P := (2 * e + 5) * (4 * e + 9) with hP
  have hPd : (4 * e + 10) * (4 * e + 9) / 2 = P := by
    rw [show (4 * e + 10) * (4 * e + 9) = 2 * P by rw [hP]; ring]
    simp
  rw [hPd]
  set u := 2 * (e + 3) * P + r' + 1 with hu
  have hs : 4 * (e + 3) * P + 2 * (r' + 1) = 2 * u := by rw [hu]; ring
  rw [hs]
  have hdiv : 2 * u * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [mul_assoc]; simp
  rw [hdiv]
  have h5 : 2 * u - 1 = (4 * (e + 3) * P + 1) + 2 * r' := by omega
  have h6 : u * (2 * u - 1) - 2 * u * r' = u * (4 * (e + 3) * P + 1) := by
    rw [h5, mul_add, show u * (2 * r') = 2 * u * r' by ring, Nat.add_sub_cancel]
  rw [h6]
  have hu2 : 2 ≤ u := by
    have : 0 < P := by positivity
    have : 0 < 2 * (e + 3) * P := by positivity
    omega
  have hP0 : 0 < P := by positivity
  nlinarith [Nat.mul_le_mul_left (2 * (e + 3) * P) hu2]
