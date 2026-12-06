import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25362_aux

def L (k : Fin 3) (X : Fin 4 → Fin 3) (i : Fin 4) (a : Bool) : Fin 3 := if a then -k - X i else X i

def M (k : Fin 3) (X : Fin 4 → Fin 3) (a b : Bool) : Fin 3 :=
  if L k X 0 a = L k X 1 b then -k - L k X 0 a else k

def N (k : Fin 3) (X : Fin 4 → Fin 3) (a b : Bool) : Fin 3 :=
  if L k X 2 a = L k X 3 b then -k - L k X 2 a else k

theorem core1 : ∀ (k : Fin 3) (X : Fin 4 → Fin 3), (∀ i, X i ≠ k) →
    ∀ a b : Bool, M k X a b ≠ L k X 0 a ∧ M k X a b ≠ L k X 1 b ∧ N k X a b ≠ L k X 2 a ∧ N k X a b ≠ L k X 3 b := by
  decide +kernel

theorem core2 : ∀ (k : Fin 3) (X : Fin 4 → Fin 3), (∀ i, X i ≠ k) →
    ∀ b : Bool, M k X false b ≠ M k X true b ∧ N k X false b ≠ N k X true b := by
  decide +kernel

theorem core3 : ∀ (c : Bool) (k : Fin 3) (X : Fin 4 → Fin 3), (∀ i, X i ≠ k) →
    ((X 0 = X 1 ↔ X 2 = X 3) ↔ c = false) →
    ∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → M k X a b ≠ N k X g d := by
  decide +kernel

theorem core (c : Bool) (k : Fin 3) (X : Fin 4 → Fin 3) (h1 : ∀ i, X i ≠ k)
    (h2 : (X 0 = X 1 ↔ X 2 = X 3) ↔ c = false) :
    (∀ a b : Bool, M k X a b ≠ L k X 0 a ∧ M k X a b ≠ L k X 1 b ∧ N k X a b ≠ L k X 2 a ∧ N k X a b ≠ L k X 3 b) ∧
    (∀ b : Bool, M k X false b ≠ M k X true b ∧ N k X false b ≠ N k X true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → M k X a b ≠ N k X g d) :=
  ⟨core1 k X h1, core2 k X h1, core3 c k X h1 h2⟩

theorem third : ∀ k u v : Fin 3, u ≠ v → u ≠ k → v ≠ k → v = -k - u := by decide

end PEqualNP.Outside.L_lib_25362_aux

open PEqualNP.Outside.L_lib_25362_aux in
theorem PEqualNP.Outside.L_lib_25362 : (
  ∀ (c : Bool) (l : Fin 4 → Bool → Fin 3),
    (∀ i : Fin 4, l i false ≠ l i true) → (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) → (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) →
    ∃ m n : Bool → Bool → Fin 3,
    (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
    (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d)
  ) := by
  intro c l h1 hk h3
  obtain ⟨k, hk⟩ := hk
  have hl : l = L k (fun i => l i false) := by
    funext i a
    cases a
    · rfl
    · exact third k _ _ (h1 i) (hk i false) (hk i true)
  have := core c k (fun i => l i false) (fun i => hk i false) h3
  rw [hl]
  exact ⟨M k _, N k _, this⟩
