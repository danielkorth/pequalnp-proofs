import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171473_aux

theorem growthM (M E : ℕ) : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M * (t + 1) ^ E ≤ 2 ^ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt E (by norm_num : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((M : ℝ) * 2 ^ E + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  refine ⟨N + 1, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ hpos (by positivity), one_mul] at h1
  have h2' : (n : ℝ) ^ E * ((M : ℝ) * 2 ^ E) ≤ 2 ^ n := by
    have : (n : ℝ) ^ E * ((M : ℝ) * 2 ^ E) ≤ (n : ℝ) ^ E * ((M : ℝ) * 2 ^ E + 1) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ E := by positivity
      nlinarith
    linarith
  have h2 : n ^ E * (M * 2 ^ E) ≤ 2 ^ n := by exact_mod_cast h2'
  have h3 : (n + 1) ^ E ≤ (2 * n) ^ E := Nat.pow_le_pow_left (by omega) _
  calc M * (n + 1) ^ E ≤ M * (2 * n) ^ E := Nat.mul_le_mul_left _ h3
    _ = n ^ E * (M * 2 ^ E) := by rw [mul_pow]; ring
    _ ≤ 2 ^ n := h2

theorem eval_le (q : Polynomial ℕ) (n M : ℕ) (hn : n ≤ M) (hM : 1 ≤ M) :
    q.eval n ≤ q.eval 1 * M ^ q.natDegree := by
  have h1 : q.eval 1 = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i := by
    rw [Polynomial.eval_eq_sum_range]; simp
  rw [h1, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ q.natDegree := by
    have := Finset.mem_range.1 hi
    omega
  exact Nat.mul_le_mul_left _
    (le_trans (Nat.pow_le_pow_left hn i) (Nat.pow_le_pow_right hM hi'))

theorem asym (q : Polynomial ℕ) (d : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      d * (2 * q.eval (k + k) + 2 * (k * 2 ^ ((k + 1) / 2))) ≤ 2 ^ k := by
  obtain ⟨T, hT⟩ := growthM (d * (2 * (q.eval 1 * 4 ^ q.natDegree) + 8)) (q.natDegree + 1)
  refine ⟨2 * T, fun k hk => ?_⟩
  set t := k / 2 with ht
  set c := q.eval 1
  set D := q.natDegree
  have hTt : T ≤ t := by omega
  have hq : q.eval (k + k) ≤ c * (4 * (t + 1)) ^ D := eval_le q _ _ (by omega) (by omega)
  have hx : (k + 1) / 2 ≤ t + 1 := by omega
  have hpw : 2 ^ ((k + 1) / 2) ≤ 2 * 2 ^ t := by
    calc 2 ^ ((k + 1) / 2) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) hx
      _ = 2 * 2 ^ t := by ring
  have hk2 : 2 ^ t * 2 ^ t ≤ 2 ^ k := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hone : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hp1 : (t + 1) ^ D ≤ (t + 1) ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : t + 1 ≤ (t + 1) ^ (D + 1) := by
    calc t + 1 = (t + 1) ^ 1 := (pow_one _).symm
      _ ≤ (t + 1) ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e4 : (4 * (t + 1)) ^ D = 4 ^ D * (t + 1) ^ D := mul_pow _ _ _
  have hkt : k ≤ 2 * (t + 1) := by omega
  have hA : 2 * q.eval (k + k) ≤ 2 * (c * 4 ^ D) * (t + 1) ^ (D + 1) * 2 ^ t := by
    calc 2 * q.eval (k + k) ≤ 2 * (c * (4 ^ D * (t + 1) ^ D)) := by rw [← e4]; omega
      _ = 2 * (c * 4 ^ D) * (t + 1) ^ D * 1 := by ring
      _ ≤ 2 * (c * 4 ^ D) * (t + 1) ^ (D + 1) * 2 ^ t := by gcongr
  have hB : 2 * (k * 2 ^ ((k + 1) / 2)) ≤ 8 * (t + 1) ^ (D + 1) * 2 ^ t := by
    calc 2 * (k * 2 ^ ((k + 1) / 2)) ≤ 2 * ((2 * (t + 1)) * (2 * 2 ^ t)) := by gcongr
      _ = 8 * (t + 1) * 2 ^ t := by ring
      _ ≤ 8 * (t + 1) ^ (D + 1) * 2 ^ t := by gcongr
  have hM := hT t hTt
  calc d * (2 * q.eval (k + k) + 2 * (k * 2 ^ ((k + 1) / 2)))
      ≤ d * (2 * (c * 4 ^ D) * (t + 1) ^ (D + 1) * 2 ^ t
          + 8 * (t + 1) ^ (D + 1) * 2 ^ t) := by gcongr
    _ = d * (2 * (c * 4 ^ D) + 8) * (t + 1) ^ (D + 1) * 2 ^ t := by ring
    _ ≤ 2 ^ t * 2 ^ t := by gcongr
    _ ≤ 2 ^ k := hk2

theorem key (A : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → Bool) (k : ℕ) (x : Fin (k + k) → Bool)
    (m : ℕ) (hm : m = k) :
    PEqualNP.Represents.adjFun (k := m) (l := m) (A m) (fun i => (List.ofFn x).getD i false)
      = PEqualNP.Represents.adjFun (A k) x := by
  subst hm
  congr 1
  funext i
  simp

theorem mono {n m : ℕ} (A : Fin n → Fin m → Bool) (s t : ℕ) (h : s ≤ t)
    (hs : PEqualNP.Represents.RepSizeAtMost A s) : PEqualNP.Represents.RepSizeAtMost A t := by
  obtain ⟨C, h1, h2, h3⟩ := hs
  exact ⟨C, h1, le_trans h2 h, h3⟩

end PEqualNP.Outside.L_meta_171473_aux

open PEqualNP.Outside.L_meta_171473_aux in
theorem PEqualNP.Outside.L_meta_171473 : (
  (∀ (k l s : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool), PEqualNP.MetaComplexity.HasCircuitSize (k + l) (PEqualNP.Represents.adjFun A) s → PEqualNP.Represents.RepSizeAtMost A (2 * s + 2 * 2 ^ k + k * 2 ^ ((k + 1) / 2) + 2 * 2 ^ l + l * 2 ^ ((l + 1) / 2))) →
    ∀ (A : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → Bool) (d : ℕ), 0 < d →
    (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ¬ PEqualNP.Represents.RepSizeAtMost (A k) (4 * 2 ^ k + 2 ^ k / d)) →
    {x : List Bool | Even x.length ∧ PEqualNP.Represents.adjFun (k := x.length / 2) (l := x.length / 2) (A (x.length / 2)) (fun i => x.getD i false) = true} ∈ PEqualNP.Library.NP →
    ¬ PEqualNP.Library.NP ⊆ PEqualNP.CircuitLowerBounds.PPoly
  ) := by
  intro hconv A d hd hhard hNP hsub
  obtain ⟨p, hp⟩ := hsub hNP
  obtain ⟨K, hK⟩ := asym p d
  obtain ⟨k, hkK, hnot⟩ := hhard K
  obtain ⟨C, hfan, hsize, hdec⟩ := hp (k + k)
  have hcs : PEqualNP.MetaComplexity.HasCircuitSize (k + k) (PEqualNP.Represents.adjFun (A k))
      (p.eval (k + k)) := by
    refine ⟨C, hfan, hsize, fun x => ?_⟩
    have hd' := hdec (List.ofFn x) (by simp)
    have hm : (List.ofFn x).length / 2 = k := by simp; omega
    have hev : Even (List.ofFn x).length := by simp
    have hd2 : C.eval (List.ofFn x) = true ↔ (Even (List.ofFn x).length ∧
        PEqualNP.Represents.adjFun (k := (List.ofFn x).length / 2) (l := (List.ofFn x).length / 2)
          (A ((List.ofFn x).length / 2)) (fun i => (List.ofFn x).getD i false) = true) := hd'
    rw [key A k x _ hm] at hd2
    clear hd'
    cases h : C.eval (List.ofFn x) <;> cases h' : PEqualNP.Represents.adjFun (A k) x <;>
      simp_all
  have hr := hconv k k _ (A k) hcs
  apply hnot
  refine mono _ _ _ ?_ hr
  have h1 := hK k hkK
  have h2 : 2 * p.eval (k + k) + 2 * (k * 2 ^ ((k + 1) / 2)) ≤ 2 ^ k / d := by
    rw [Nat.le_div_iff_mul_le hd]; linarith
  linarith
