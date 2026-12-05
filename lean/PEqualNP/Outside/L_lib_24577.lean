import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24577_aux

theorem double (n : ℕ) (P : Fin n × Fin n → Prop) [DecidablePred P]
    (hs : ∀ a b, P (a, b) ↔ P (b, a)) (hi : ∀ a, ¬ P (a, a)) :
    (Finset.univ.filter P).card = 2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ P p).card := by
  have h1 : Finset.univ.filter P = (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ P p) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ P p) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases lt_trichotomy a b with h' | h' | h'
      · exact Or.inl ⟨h', h⟩
      · subst h'; exact absurd h (hi a)
      · exact Or.inr ⟨h', h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have h2 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ P p)
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ P p) := by
    rw [Finset.disjoint_filter]
    rintro p _ ⟨h, _⟩ ⟨h', _⟩
    exact lt_asymm h h'
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ P p).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ P p).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · rintro ⟨a, b⟩ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Prod.swap] at h ⊢
      exact ⟨h.1, (hs a b).1 h.2⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Prod.swap] at h ⊢
      exact ⟨h.1, (hs a b).1 h.2⟩
    · intro p _; simp
    · intro p _; simp
  rw [h1, Finset.card_union_of_disjoint h2, h3]; ring

theorem card_prod (n : ℕ) (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ v, (Finset.univ.filter fun y => P (v, y)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

end PEqualNP.Outside.L_lib_24577_aux

open PEqualNP.Outside.L_lib_24577_aux in
theorem PEqualNP.Outside.L_lib_24577 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    (∀ (v : Fin n) (b : Fin 3), b ≠ c v →
      (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = c v).card ≤
      (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = b).card) →
    3 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2).card ≤
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true).card
  ) := by
  intro n adj c hsym hirr hb
  have hS := double n (fun p => adj p.1 p.2 = true ∧ c p.1 = c p.2)
    (fun a b => by simp only; rw [hsym a b, eq_comm (a := c a)]) (fun a => by simp [hirr])
  have hD := double n (fun p => adj p.1 p.2 = true)
    (fun a b => by simp only; rw [hsym a b]) (fun a => by simp [hirr])
  have key : 3 * (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true ∧ c p.1 = c p.2).card ≤
      (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card := by
    rw [card_prod n (fun p => adj p.1 p.2 = true ∧ c p.1 = c p.2), card_prod n (fun p => adj p.1 p.2 = true),
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    simp only
    have hd : (Finset.univ.filter fun y => adj v y = true).card =
        ∑ b, (Finset.univ.filter fun y => adj v y = true ∧ c y = b).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp only [Finset.filter_filter]
    rw [hd]
    have : ∀ b ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.filter fun y => adj v y = true ∧ c v = c y).card ≤
        (Finset.univ.filter fun y => adj v y = true ∧ c y = b).card := by
      intro b _
      have e : (Finset.univ.filter fun y => adj v y = true ∧ c v = c y) =
          (Finset.univ.filter fun y => adj v y = true ∧ c y = c v) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm (a := c v)]
      rw [e]
      by_cases h : b = c v
      · subst h; exact le_rfl
      · exact hb v b h
    have := Finset.sum_le_sum this
    simpa using this
  omega
