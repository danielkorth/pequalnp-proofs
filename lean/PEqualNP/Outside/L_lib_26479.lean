import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26479_aux

def nxt (len a k : ℕ) : ℕ := if k + 1 < len then k + 1 else a

theorem nxt_lt (len a k : ℕ) (ha : a < len) (_hk : k < len) : nxt len a k < len := by
  unfold nxt; split_ifs <;> omega

theorem iter_lt (len a : ℕ) (ha : a < len) (h0 : 0 < len) : ∀ i : ℕ, (nxt len a)^[i] 0 < len := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [Function.iterate_succ_apply']; exact nxt_lt len a _ ha ih

theorem walk_step (N : List (List ℕ)) (L : List ℕ) (a : ℕ) (ha : a < L.length)
    (h : ∀ k : ℕ, k < L.length → L.getD (nxt L.length a k) 0 ∈ N.getD (L.getD k 0) []) (i : ℕ) :
    L.getD ((nxt L.length a)^[i + 1] 0) 0 ∈ N.getD (L.getD ((nxt L.length a)^[i] 0) 0) [] := by
  rw [Function.iterate_succ_apply']
  exact h _ (iter_lt L.length a ha (by omega) i)

theorem walk_mem (L : List ℕ) (a : ℕ) (ha : a < L.length) (i : ℕ) :
    L.getD ((nxt L.length a)^[i] 0) 0 ∈ L := by
  have := iter_lt L.length a ha (by omega) i
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

end PEqualNP.Outside.L_lib_26479_aux

open PEqualNP.Outside.L_lib_26479_aux in
theorem PEqualNP.Outside.L_lib_26479 : (
  let N : List (List ℕ) := [[2, 6, 7], [2, 4], [3, 6, 7, 10], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1], [4, 7, 8]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => ([0, 7, 8, 9] : List ℕ).getD ((nxt ([0, 7, 8, 9] : List ℕ).length 0)^[i] 0) 0,
    fun i => ([1, 2, 6] : List ℕ).getD ((nxt ([1, 2, 6] : List ℕ).length 0)^[i] 0) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨walk_step N [0, 7, 8, 9] 0 (by decide) (by decide) i, walk_step N [1, 2, 6] 0 (by decide) (by decide) i⟩
  · intro i j h
    have h1 := walk_mem [0, 7, 8, 9] 0 (by decide) i
    have h2 := walk_mem [1, 2, 6] 0 (by decide) j
    simp only at h
    rw [h] at h1
    revert h1 h2
    generalize ([1, 2, 6] : List ℕ).getD ((nxt ([1, 2, 6] : List ℕ).length 0)^[j] 0) 0 = w
    decide +revert
