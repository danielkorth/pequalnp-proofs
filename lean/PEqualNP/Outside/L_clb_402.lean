import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_402_aux
open Finset

theorem descRatio (n v j : ℕ) (h : n ≤ v) :
    n.descFactorial j * v ^ j ≤ n ^ j * v.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (n - j) * v ≤ n * (v - j) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      apply Nat.sub_le_sub_left
      calc n * j = j * n := Nat.mul_comm _ _
        _ ≤ j * v := Nat.mul_le_mul_left _ h
    calc (n - j) * n.descFactorial j * (v ^ j * v)
        = (n.descFactorial j * v ^ j) * ((n - j) * v) := by ring
      _ ≤ (n ^ j * v.descFactorial j) * (n * (v - j)) := Nat.mul_le_mul ih h2
      _ = n ^ j * n * ((v - j) * v.descFactorial j) := by ring

theorem chooseRatio (n v j : ℕ) (h : n ≤ v) :
    n.choose j * v ^ j ≤ n ^ j * v.choose j := by
  have := descRatio n v j h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at this
  have hf := Nat.factorial_pos j
  have : j.factorial * (n.choose j * v ^ j) ≤ j.factorial * (n ^ j * v.choose j) := by
    calc j.factorial * (n.choose j * v ^ j) = j.factorial * n.choose j * v ^ j := by ring
      _ ≤ n ^ j * (j.factorial * v.choose j) := this
      _ = j.factorial * (n ^ j * v.choose j) := by ring
  exact Nat.le_of_mul_le_mul_left this hf

theorem permOf {v : ℕ} (S T : Finset (Fin v)) (h : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin v), S.map π.toEmbedding = T := by
  classical
  let e : S ≃ T := Finset.equivOfCardEq h
  let π : Equiv.Perm (Fin v) := Equiv.extendSubtype (p := (· ∈ S)) (q := (· ∈ T)) e
  refine ⟨π, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have : π x = (e ⟨x, hx⟩ : Fin v) := Equiv.extendSubtype_apply_of_mem e x hx
    simp only [Equiv.toEmbedding_apply]
    rw [this]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_map, h]

theorem doubleCount {W : Type*} {v n : ℕ} (Ω : Finset W) (U : W → Finset (Fin v))
    (hU : ∀ w ∈ Ω, (U w).card = n) (j : ℕ) [∀ T : Finset (Fin v), DecidablePred fun w => T ⊆ U w] :
    ∑ T ∈ (univ : Finset (Fin v)).powersetCard j, (Ω.filter (fun w => T ⊆ U w)).card
      = Ω.card * n.choose j := by
  classical
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← card_filter, one_mul, ← hU w hw, ← card_powersetCard]
  congr 1
  ext T
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

theorem main {W : Type*} {v n : ℕ} (Ω : Finset W) (U : W → Finset (Fin v))
    (hU : ∀ w ∈ Ω, (U w).card = n)
    (act : Equiv.Perm (Fin v) → W → W)
    (hact : ∀ π w, w ∈ Ω → act π w ∈ Ω)
    (hinv : ∀ π w, act π⁻¹ (act π w) = w)
    (hUact : ∀ π w, U (act π w) = (U w).map π.toEmbedding)
    (S : Finset (Fin v)) [∀ T : Finset (Fin v), DecidablePred fun w => T ⊆ U w] :
    ((Ω.filter (fun w => S ⊆ U w)).card : ℚ) / Ω.card ≤ ((n : ℚ) / v) ^ S.card := by
  have hinv' : ∀ π w, act π (act π⁻¹ w) = w := fun π w => by simpa using hinv π⁻¹ w
  have key : ∀ T : Finset (Fin v), T.card = S.card →
      (Ω.filter (fun w => T ⊆ U w)).card = (Ω.filter (fun w => S ⊆ U w)).card := by
    intro T hT
    obtain ⟨π, hπ⟩ := permOf S T hT.symm
    subst hπ
    apply Finset.card_nbij' (act π⁻¹) (act π)
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨hact _ _ hw.1, ?_⟩
      rw [hUact]
      intro x hx
      rw [mem_map_equiv]
      apply hw.2
      rw [mem_map_equiv]
      simpa [Equiv.Perm.inv_def] using hx
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨hact _ _ hw.1, ?_⟩
      rw [hUact]
      intro x hx
      rw [mem_map_equiv] at hx
      rw [mem_map_equiv]
      exact hw.2 hx
    · intro w _
      exact hinv' _ _
    · intro w _
      exact hinv _ _
  set N := (Ω.filter (fun w => S ⊆ U w)).card with hN
  have hdc := doubleCount Ω U hU S.card
  rw [sum_congr rfl (fun T hT => key T (mem_powersetCard.1 hT).2), sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, smul_eq_mul] at hdc
  have hRHS : (0 : ℚ) ≤ ((n : ℚ) / v) ^ S.card := by positivity
  rcases Ω.eq_empty_or_nonempty with hΩ | ⟨w0, hw0⟩
  · simpa [hΩ] using hRHS
  have hnv : n ≤ v := by
    rw [← hU w0 hw0]
    simpa using card_le_univ (U w0)
  have hjv : S.card ≤ v := by simpa using card_le_univ S
  have hcpos : 0 < v.choose S.card := Nat.choose_pos hjv
  have hΩpos : 0 < Ω.card := card_pos.2 ⟨w0, hw0⟩
  have hcr := chooseRatio n v S.card hnv
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    have : S.card = 0 := by omega
    rw [this]; simp
    exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hΩpos) (by positivity)]
  have hdcq : (v.choose S.card : ℚ) * N = Ω.card * n.choose S.card := by exact_mod_cast hdc
  have hcrq : (n.choose S.card : ℚ) * v ^ S.card ≤ n ^ S.card * v.choose S.card := by
    exact_mod_cast hcr
  have hcq : (0 : ℚ) < v.choose S.card := by exact_mod_cast hcpos
  have hΩq : (0 : ℚ) < Ω.card := by exact_mod_cast hΩpos

  have : (v.choose S.card : ℚ) * (N * v ^ S.card) ≤ v.choose S.card * (n ^ S.card * Ω.card) := by
    calc (v.choose S.card : ℚ) * (N * v ^ S.card) = Ω.card * (n.choose S.card * v ^ S.card) := by
          rw [← mul_assoc, hdcq]; ring
      _ ≤ Ω.card * (n ^ S.card * v.choose S.card) := mul_le_mul_of_nonneg_left hcrq hΩq.le
      _ = v.choose S.card * (n ^ S.card * Ω.card) := by ring
  exact le_of_mul_le_mul_left this hcq

abbrev Wt (v : ℕ) := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) ×
  Finset (Finset (Fin v))

def mapE {v : ℕ} (π : Equiv.Perm (Fin v)) : Finset (Fin v) ↪ Finset (Fin v) :=
  ⟨fun e => e.map π.toEmbedding, Finset.map_injective _⟩

def act {v : ℕ} (π : Equiv.Perm (Fin v)) (w : Wt v) : Wt v :=
  (fun i => (w.1 i).map π.toEmbedding, w.2.1, fun i j => (w.2.2.1 i j).map π.toEmbedding,
    w.2.2.2.map (mapE π))

theorem mapE_inv {v : ℕ} (π : Equiv.Perm (Fin v)) (e : Finset (Fin v)) :
    mapE π⁻¹ (mapE π e) = e := by
  ext x; simp [mapE, mem_map_equiv, Equiv.Perm.inv_def]

theorem act_inv {v : ℕ} (π : Equiv.Perm (Fin v)) (w : Wt v) : act π⁻¹ (act π w) = w := by
  obtain ⟨B, σ, m, E⟩ := w
  simp only [act, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · funext i; exact mapE_inv π (B i)
  · funext i j; exact mapE_inv π (m i j)
  · rw [Finset.map_map]
    conv_rhs => rw [← Finset.map_refl (s := E)]
    congr 1
    ext e : 1
    exact mapE_inv π e

end PEqualNP.Outside.L_clb_402_aux

open PEqualNP.Outside.L_clb_402_aux in
theorem PEqualNP.Outside.L_clb_402 : (
  ∀ (v k s : ℕ) (S : Finset (Fin v)),
    let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
      fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
    let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
      fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
    let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
      fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
    let IsOrderedMatching : Finset (Fin v) → (Fin 4 → Finset (Fin v)) → Prop :=
      fun S0 m0 => (∀ j, m0 j ∈ S0.powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (m0 j) (m0 j');
    let IsValid : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop :=
      fun w => IsBlockTriple w.1 ∧ (∀ i, IsOrderedMatching (w.1 i) (w.2.2.1 i)) ∧
        w.2.2.2 ⊆ background w.1 ∧ w.2.2.2.card = s;
    let outcomes : Finset ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) :=
      @Finset.filter _ IsValid (fun w => Classical.propDecidable (IsValid w)) Finset.univ;
    let outcomeProb : (((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop) → ℚ :=
      fun P => ((@Finset.filter _ P (fun w => Classical.propDecidable (P w)) outcomes).card : ℚ) /
        (outcomes.card : ℚ);
    outcomeProb (fun o => S ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1) ≤ (3 * (k : ℚ) / v) ^ S.card
  ) := by
  intro v k s S forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes outcomeProb
  classical
  have hU : ∀ w ∈ outcomes, ((Finset.univ : Finset (Fin 3)).biUnion w.1).card = 3 * k := by
    intro w hw
    simp only [outcomes, IsValid, IsBlockTriple, Finset.mem_filter] at hw
    rw [Finset.card_biUnion (fun i _ j _ hij => hw.2.1.2 i j hij)]
    simp [hw.2.1.1]
  have hUact : ∀ (π : Equiv.Perm (Fin v)) (w : Wt v),
      (Finset.univ : Finset (Fin 3)).biUnion (act π w).1
        = ((Finset.univ : Finset (Fin 3)).biUnion w.1).map π.toEmbedding := by
    intro π w
    ext x
    simp [act, Finset.mem_map_equiv]
  have hact : ∀ (π : Equiv.Perm (Fin v)) (w : Wt v), w ∈ outcomes → act π w ∈ outcomes := by
    intro π w hw
    simp only [outcomes, IsValid, IsBlockTriple, IsOrderedMatching, background, forcedEdges,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨⟨hcard, hdisj⟩, hm, hE, hEc⟩ := hw
    simp only [act]
    refine ⟨⟨fun i => by rw [Finset.card_map, hcard], fun i j hij => by
      rw [Finset.disjoint_map]; exact hdisj i j hij⟩,
      fun i => ⟨fun j => ?_, fun j j' hjj' => by rw [Finset.disjoint_map]; exact (hm i).2 j j' hjj'⟩,
      ?_, by rw [Finset.card_map, hEc]⟩
    · have := (hm i).1 j
      rw [Finset.mem_powersetCard] at this ⊢
      rw [Finset.map_subset_map, Finset.card_map]; exact this
    · intro e he
      rw [Finset.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      have h0 := hE he0
      simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.subset_univ, not_exists] at h0 ⊢
      simp only [mapE, Function.Embedding.coeFn_mk, Finset.card_map, Finset.map_subset_map]
      exact h0
  have hmain := main (n := 3 * k) outcomes (fun o => (Finset.univ : Finset (Fin 3)).biUnion o.1) hU
    act hact (fun π w => act_inv π w) hUact S
  show _ / _ ≤ _
  convert hmain using 3
  · congr 1; ext w; simp only [Finset.mem_filter]
  · push_cast; ring
