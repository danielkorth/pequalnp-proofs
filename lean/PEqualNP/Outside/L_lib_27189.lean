import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27189_aux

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

end PEqualNP.Outside.L_lib_27189_aux

open PEqualNP.Outside.L_lib_27189_aux in
theorem PEqualNP.Outside.L_lib_27189 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 4), (0, 6), (0, 10), (0, 18), (1, 7), (1, 9), (1, 11), (1, 16), (1, 19), (2, 10), (2, 15), (2, 18), (3, 6), (3, 9), (3, 10), (4, 6), (4, 12), (4, 15), (5, 7), (5, 13), (5, 14), (5, 19), (7, 8), (8, 11), (8, 13), (8, 17), (9, 13), (10, 12), (10, 15), (11, 14), (12, 17), (13, 16), (14, 16), (14, 17), (17, 18), (17, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : noExt [(0, 3), (0, 4), (0, 6), (0, 10), (0, 18), (1, 7), (1, 9), (1, 11), (1, 16), (1, 19), (2, 10), (2, 15), (2, 18), (3, 6), (3, 9), (3, 10), (4, 6), (4, 12), (4, 15), (5, 7), (5, 13), (5, 14), (5, 19), (7, 8), (8, 11), (8, 13), (8, 17), (9, 13), (10, 12), (10, 15), (11, 14), (12, 17), (13, 16), (14, 16), (14, 17), (17, 18), (17, 19)] [0, 10, 3, 6, 4, 12, 15, 2, 18, 17, 8, 13, 9, 1, 7, 5, 19, 14, 11, 16] (fun _ => none) = true := by decide +kernel
  exact sound _ col h _ _ (by intro x c hx; simp at hx) key
