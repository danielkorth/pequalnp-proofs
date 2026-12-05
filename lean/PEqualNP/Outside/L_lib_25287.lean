import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25287 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n), a ∈ S →
    (∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) →
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card * k ^ n =
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
    (Finset.univ.filter fun c : Fin n → Fin k =>
        ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v).card
  ) := by
  intro n k adj S a ha hS
  have hk : k ^ n = (Finset.univ : Finset (Fin n → Fin k)).card := by simp
  rw [hk, ← Finset.card_product, ← Finset.card_product]
  apply Finset.card_nbij'
    (fun q : (Fin n → Fin k) × (Fin n → Fin k) =>
      ((fun v => if v ∈ S then q.1 v else q.2 v),
       (fun v => if v ∈ S then q.2 v else Equiv.swap (q.2 a) (q.1 a) (q.1 v))))
    (fun p : (Fin n → Fin k) × (Fin n → Fin k) =>
      ((fun v => if v ∈ S then p.1 v else Equiv.swap (p.2 a) (p.1 a) (p.2 v)),
       (fun v => if v ∈ S then p.2 v else p.1 v)))
  · rintro ⟨c, d⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at h ⊢
    refine ⟨fun u v hu hv huv => ?_, fun u v hu hv huv => ?_⟩
    · simp only [hu, hv, ite_true]; exact h.1 u v huv
    · have key : ∀ w, (w ∉ S ∨ w = a) →
          (if w ∈ S then d w else Equiv.swap (d a) (c a) (c w)) = Equiv.swap (d a) (c a) (c w) := by
        intro w hw
        rcases hw with hw | rfl
        · simp [hw]
        · simp [ha]
      rw [key u hu, key v hv]
      exact fun he => h.1 u v huv ((Equiv.injective _) he)
  · rintro ⟨c1, c2⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have key : ∀ w, (w ∉ S ∨ w = a) →
        (if w ∈ S then c1 w else Equiv.swap (c2 a) (c1 a) (c2 w)) =
          Equiv.swap (c2 a) (c1 a) (c2 w) := by
      intro w hw
      rcases hw with hw | rfl
      · simp [hw]
      · simp [ha]
    refine ⟨fun u v huv => ?_, trivial⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, ite_true]; exact h1 u v hu hv huv
    · by_cases hua : u = a
      · rw [key u (Or.inr hua), key v (Or.inl hv)]
        exact fun he => h2 u v (Or.inr hua) (Or.inl hv) huv ((Equiv.injective _) he)
      · have := (hS u v hu hua hv).1; simp [this] at huv
    · by_cases hva : v = a
      · rw [key u (Or.inl hu), key v (Or.inr hva)]
        exact fun he => h2 u v (Or.inl hu) (Or.inr hva) huv ((Equiv.injective _) he)
      · have := (hS v u hv hva hu).2; simp [this] at huv
    · rw [key u (Or.inl hu), key v (Or.inl hv)]
      exact fun he => h2 u v (Or.inl hu) (Or.inl hv) huv ((Equiv.injective _) he)
  · rintro ⟨c, d⟩ _
    ext v <;> by_cases hv : v ∈ S <;> simp [hv, ha]
  · rintro ⟨c1, c2⟩ _
    ext v <;> by_cases hv : v ∈ S <;> simp [hv, ha]
