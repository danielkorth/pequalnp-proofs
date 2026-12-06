import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27231_aux

def conflict (E : List (ℕ × ℕ)) (a : ℕ → Option (Fin 3)) : Bool :=
  E.any (fun e => match a e.1, a e.2 with
    | some x, some y => x == y
    | _, _ => false)

def upd (a : ℕ → Option (Fin 3)) (v : ℕ) (c : Fin 3) : ℕ → Option (Fin 3) :=
  fun x => if x = v then some c else a x

def noExt (E : List (ℕ × ℕ)) : List ℕ → (ℕ → Option (Fin 3)) → Bool
  | [], a => conflict E a
  | v :: vs, a => conflict E a ||
      (noExt E vs (upd a v 0) && noExt E vs (upd a v 1) && noExt E vs (upd a v 2))

theorem conflict_sound (E : List (ℕ × ℕ)) (a : ℕ → Option (Fin 3)) (col : ℕ → Fin 3)
    (hc : ∀ x c, a x = some c → c = col x) (hp : ∀ e ∈ E, col e.1 ≠ col e.2)
    (h : conflict E a = true) : False := by
  unfold conflict at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, h⟩ := h
  revert h
  cases h1 : a e.1 with
  | none => simp
  | some x =>
    cases h2 : a e.2 with
    | none => simp
    | some y =>
      simp only [beq_iff_eq]
      intro hxy
      exact hp e he (by rw [← hc _ _ h1, ← hc _ _ h2, hxy])

theorem sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hp : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (vs : List ℕ) (a : ℕ → Option (Fin 3)), (∀ x c, a x = some c → c = col x) →
      noExt E vs a = true → False := by
  intro vs
  induction vs with
  | nil => intro a hc h; exact conflict_sound E a col hc hp h
  | cons v vs ih =>
    intro a hc h
    simp only [noExt, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨h0, h1⟩, h2⟩
    · exact conflict_sound E a col hc hp h
    · have hu : ∀ x c, upd a v (col v) x = some c → c = col x := by
        intro x c hx
        unfold upd at hx
        split_ifs at hx with hxv
        · subst hxv; exact (Option.some.inj hx).symm
        · exact hc x c hx
      have key : noExt E vs (upd a v (col v)) = true := by
        generalize hcv : col v = cv at hu
        fin_cases cv
        · exact h0
        · exact h1
        · exact h2
      exact ih _ hu key

end PEqualNP.Outside.L_lib_27231_aux

open PEqualNP.Outside.L_lib_27231_aux in
theorem PEqualNP.Outside.L_lib_27231 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 9), (0, 10), (0, 11), (0, 19), (1, 3), (1, 8), (1, 9), (1, 11), (1, 17), (2, 3), (2, 4), (2, 6), (3, 8), (3, 12), (3, 13), (3, 15), (4, 7), (4, 13), (4, 14), (4, 20), (5, 11), (5, 14), (5, 17), (5, 20), (6, 7), (6, 10), (6, 15), (6, 16), (7, 16), (7, 21), (8, 10), (8, 15), (8, 19), (9, 12), (9, 15), (10, 16), (10, 21), (11, 13), (11, 16), (11, 21), (12, 13), (12, 17), (12, 18), (12, 19), (13, 18), (14, 21), (16, 19), (17, 18), (17, 19), (17, 21), (18, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : noExt [(0, 5), (0, 9), (0, 10), (0, 11), (0, 19), (1, 3), (1, 8), (1, 9), (1, 11), (1, 17), (2, 3), (2, 4), (2, 6), (3, 8), (3, 12), (3, 13), (3, 15), (4, 7), (4, 13), (4, 14), (4, 20), (5, 11), (5, 14), (5, 17), (5, 20), (6, 7), (6, 10), (6, 15), (6, 16), (7, 16), (7, 21), (8, 10), (8, 15), (8, 19), (9, 12), (9, 15), (10, 16), (10, 21), (11, 13), (11, 16), (11, 21), (12, 13), (12, 17), (12, 18), (12, 19), (13, 18), (14, 21), (16, 19), (17, 18), (17, 19), (17, 21), (18, 20)] [3, 12, 13, 18, 17, 1, 11, 5, 0, 19, 8, 9, 15, 10, 16, 6, 21, 7, 4, 2, 14, 20] (fun _ => none) = true := by decide +kernel
  exact sound _ col h _ _ (by intro x c hx; simp at hx) key
