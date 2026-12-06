import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25271 : (
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ w, w ≠ a → adj a w = true) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => ∀ u v, adj u v = true → c u ≠ c v).card =
    (k + 1) * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card
  ) := by
  intro n k adj a hsymm hirr hadj
  rw [show ∀ s : Finset (Fin n → Fin k),
      (k + 1) * s.card = ((Finset.univ : Finset (Fin (k + 1))) ×ˢ s).card from
    fun s => by simp [Finset.card_product], eq_comm]
  apply Finset.card_nbij
    (fun q : Fin (k + 1) × (Fin n → Fin k) =>
      Fin.insertNth a q.1 (fun u => q.1.succAbove (q.2 u)))
  · rintro ⟨i, c⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ] at h ⊢
    intro u v huv
    rcases Fin.eq_self_or_eq_succAbove a u with hu | ⟨u', rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove a v with hv | ⟨v', rfl⟩ <;>
    (try subst u) <;> (try subst v)
    · simp [hirr a] at huv
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact (Fin.succAbove_ne _ _).symm
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact Fin.succAbove_ne _ _
    · simp only [Fin.insertNth_apply_succAbove]
      exact fun he => h u' v' huv (Fin.succAbove_right_injective he)
  · rintro ⟨i, c⟩ _ ⟨i', c'⟩ _ he
    simp only at he
    have h1 := congrFun he a
    simp only [Fin.insertNth_apply_same] at h1
    subst h1
    have h2 : c = c' := by
      funext u
      have := congrFun he (a.succAbove u)
      simp only [Fin.insertNth_apply_succAbove] at this
      exact Fin.succAbove_right_injective this
    rw [h2]
  · intro c hc
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ, Set.mem_image,
      Prod.exists] at hc ⊢
    have hne : ∀ u, c (a.succAbove u) ≠ c a := fun u he =>
      hc a (a.succAbove u) (hadj _ (Fin.succAbove_ne a u)) he.symm
    choose f hf using fun u => Fin.exists_succAbove_eq (hne u)
    refine ⟨c a, f, fun u v huv he => ?_, ?_⟩
    · exact hc _ _ huv (by rw [← hf u, ← hf v, he])
    · funext w
      rcases Fin.eq_self_or_eq_succAbove a w with hw | ⟨u, rfl⟩
      · subst w
        simp only [Fin.insertNth_apply_same]
      · simp only [Fin.insertNth_apply_succAbove, hf]
