import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27063_aux

def stp (N : List (List ℕ)) (a : ℕ → Bool) : ℕ → Bool := fun x => a x && (N.getD x []).any a

def core (N : List (List ℕ)) (k : ℕ) (a : ℕ → Bool) : ℕ → Bool := (stp N)^[k] a

theorem core_ge (N : List (List ℕ)) (t a : ℕ → Bool)
    (ht : ∀ x, t x = true → ∃ w ∈ N.getD x [], t w = true) (hta : ∀ x, t x = true → a x = true) :
    ∀ k x, t x = true → core N k a x = true := by
  intro k
  induction k with
  | zero => intro x hx; exact hta x hx
  | succ k ih =>
    intro x hx
    simp only [core, Function.iterate_succ_apply'] at ih ⊢
    simp only [stp, Bool.and_eq_true, List.any_eq_true]
    obtain ⟨w, hw, htw⟩ := ht x hx
    exact ⟨ih x hx, w, hw, ih w htw⟩

def ext (n : ℕ) (s : Fin n → Bool) : ℕ → Bool := fun x => if h : x < n then s ⟨x, h⟩ else false

def cmb (s1 : Fin 6 → Bool) (s2 : Fin 5 → Bool) : Fin 11 → Bool :=
  fun x => if h : x.val < 6 then s1 ⟨x.val, h⟩ else s2 ⟨x.val - 6, by omega⟩

theorem fin_check0 : ∀ s1 : Fin 6 → Bool, ∀ s2 : Fin 5 → Bool, cmb s1 s2 ⟨0, by decide⟩ = true →
    (∀ x : Fin 11, cmb s1 s2 x = true → ((([[2, 4], [2, 3, 7], [3, 4], [0, 4, 5, 9], [1, 3, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] : List (List ℕ)).getD x.val []).any (ext 11 (cmb s1 s2))) = true) →
    core [[2, 4], [2, 3, 7], [3, 4], [0, 4, 5, 9], [1, 3, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] 12 (fun x => !(ext 11 (cmb s1 s2) x) && decide (x < 11)) 1 = false := by
  decide +kernel

theorem fin_check : ∀ s : Fin 11 → Bool, s ⟨0, by decide⟩ = true →
    (∀ x : Fin 11, s x = true → ((([[2, 4], [2, 3, 7], [3, 4], [0, 4, 5, 9], [1, 3, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] : List (List ℕ)).getD x.val []).any (ext 11 s)) = true) →
    core [[2, 4], [2, 3, 7], [3, 4], [0, 4, 5, 9], [1, 3, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]] 12 (fun x => !(ext 11 s x) && decide (x < 11)) 1 = false := by
  intro s
  have hs : cmb (fun i => s ⟨i.val, by omega⟩) (fun i => s ⟨i.val + 6, by omega⟩) = s := by
    funext x
    unfold cmb
    split_ifs with h
    · rfl
    · exact congrArg s (Fin.ext (by simp; omega))
  rw [← hs]
  exact fin_check0 _ _

end PEqualNP.Outside.L_lib_27063_aux

open PEqualNP.Outside.L_lib_27063_aux in
theorem PEqualNP.Outside.L_lib_27063 : (
  let N : List (List ℕ) := [[2, 4], [2, 3, 7], [3, 4], [0, 4, 5, 9], [1, 3, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  have hlt : ∀ x, x < 11 → ∀ w ∈ N.getD x [], w < 11 := by decide
  have hpl : ∀ i, p i < 11 := by
    intro i
    induction i with
    | zero => rw [hp0]; decide
    | succ i ih => exact hlt _ ih _ (hstep i).1
  have hql : ∀ i, q i < 11 := by
    intro i
    induction i with
    | zero => rw [hq0]; decide
    | succ i ih => exact hlt _ ih _ (hstep i).2
  classical
  let s : Fin 11 → Bool := fun x => decide (∃ i, p i = x.val)
  let t : ℕ → Bool := fun x => decide (∃ j, q j = x)
  have hs0 : s ⟨0, by decide⟩ = true := by simp only [s, decide_eq_true_eq]; exact ⟨0, hp0⟩
  have hsc : ∀ x : Fin 11, s x = true → ((N.getD x.val []).any (ext 11 s)) = true := by
    intro x hx
    simp only [s, decide_eq_true_eq] at hx
    obtain ⟨i, hi⟩ := hx
    rw [List.any_eq_true]
    refine ⟨p (i + 1), hi ▸ (hstep i).1, ?_⟩
    simp only [ext, hpl (i + 1), dite_true, s, decide_eq_true_eq]
    exact ⟨i + 1, rfl⟩
  have hc := fin_check s hs0 hsc
  have ht : ∀ x, t x = true → ∃ w ∈ N.getD x [], t w = true := by
    intro x hx
    simp only [t, decide_eq_true_eq] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨q (j + 1), hj ▸ (hstep j).2, by simp only [t, decide_eq_true_eq]; exact ⟨j + 1, rfl⟩⟩
  have hta : ∀ x, t x = true → (!(ext 11 s x) && decide (x < 11)) = true := by
    intro x hx
    simp only [t, decide_eq_true_eq] at hx
    obtain ⟨j, hj⟩ := hx
    have hx8 : x < 11 := hj ▸ hql j
    simp only [ext, hx8, dite_true, s, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, decide_eq_true_eq, and_true]
    rintro ⟨i, hi⟩
    exact hdis i j (hi.trans hj.symm)
  have := core_ge N t _ ht hta 12 1 (by simp only [t, decide_eq_true_eq]; exact ⟨0, hq0⟩)
  rw [hc] at this
  exact Bool.false_ne_true this
