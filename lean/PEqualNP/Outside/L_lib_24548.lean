import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24548 : (
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop) (c : Fin n → ZMod 3) (u v : Fin n),
    (∀ x y, Adj x y → Adj y x) →
    (∀ x, ¬ Adj x x) →
    Adj u v → c u = c v →
    (∀ x y, Adj x y → c x = c y → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
    let c' : Fin n → ZMod 3 := fun z => if z = v then c v + 1 else c z
    let t : Fin n → Fin n → ℤ := fun x y =>
      if c y = c x + 1 then 1 else if c y = c x - 1 then -1 else if x = u then 3 else -3
    let t' : Fin n → Fin n → ℤ := fun x y =>
      if c' y = c' x + 1 then 1 else if c' y = c' x - 1 then -1 else if y = v then -3 else 3
    let psi : Fin n → ℤ := fun z => if z = v then -2 else 0
    (∀ x y, Adj x y → t' x y = t x y + psi y - psi x) ∧
    (∀ x y, Adj x y →
      (c' x = c' y ↔ (x = v ∧ c y = c v + 1) ∨ (y = v ∧ c x = c v + 1)))
  ) := by
  intro n Adj c u v hsym hirr huv hcu huniq c' t t' psi
  have hne : u ≠ v := fun h => hirr u (h ▸ huv)
  have key1 : ∀ x y, Adj x y → x ≠ v → y ≠ v → c x ≠ c y := by
    intro x y h hx hy hc
    rcases huniq x y h hc with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hy h2
    · exact hx h1
  have key2 : ∀ x, Adj x v → c x = c v → x = u := by
    intro x h hc
    rcases huniq x v h hc with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd (h1 ▸ h) (hirr v)
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · by_cases hx : x = v
    · have hy : y ≠ v := fun hy => hirr x (by rw [hy, ← hx] at hxy; exact hxy)
      have hxu : x ≠ u := fun h => hne (h ▸ hx)
      simp only [t', t, c', psi, hx, hy, ↓reduceIte]
      rw [hx] at hxu
      simp only [hxu, ↓reduceIte]
      generalize c y = b
      generalize c v = a
      revert a b; decide
    · by_cases hy : y = v
      · have hk : c x = c v → x = u := fun hc => key2 x (hy ▸ hxy) hc
        simp only [t', t, c', psi, hx, hy, ↓reduceIte]
        by_cases hxu : x = u
        · simp only [hxu, ↓reduceIte]
          rw [hcu]
          generalize c v = b
          revert b; decide
        · simp only [hxu, ↓reduceIte]
          have hcx : c x ≠ c v := fun h => hxu (hk h)
          revert hcx
          generalize c x = a
          generalize c v = b
          revert a b; decide
      · have hk := key1 x y hxy hx hy
        simp only [t', t, c', psi, hx, hy, ↓reduceIte]
        revert hk
        by_cases hxu : x = u
        · simp only [hxu, ↓reduceIte]
          generalize c u = a
          generalize c y = b
          revert a b; decide
        · simp only [hxu, ↓reduceIte]
          generalize c x = a
          generalize c y = b
          revert a b; decide
  · by_cases hx : x = v
    · have hy : y ≠ v := fun hy => hirr x (by rw [hy, ← hx] at hxy; exact hxy)
      simp only [c', hx, hy, ↓reduceIte, true_and, false_and, or_false]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · by_cases hy : y = v
      · simp only [c', hx, hy, ↓reduceIte, true_and, false_and, false_or]
      · have hk := key1 x y hxy hx hy
        simp only [c', hx, hy, ↓reduceIte, false_and, or_false, iff_false]
        exact hk
