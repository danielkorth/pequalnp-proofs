import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27364_aux

def upd (a : ℕ → Option (Fin 3)) (v : ℕ) (c : Fin 3) : ℕ → Option (Fin 3) :=
  fun x => if x = v then some c else a x

def bad (G : List (List ℕ)) (a : ℕ → Option (Fin 3)) (v : ℕ) (c : Fin 3) : Bool :=
  (G.getD v []).any (fun u => a u == some c)

def noExt (G : List (List ℕ)) : List ℕ → (ℕ → Option (Fin 3)) → Bool
  | [], _ => false
  | v :: vs, a => (bad G a v 0 || noExt G vs (upd a v 0)) && (bad G a v 1 || noExt G vs (upd a v 1)) &&
      (bad G a v 2 || noExt G vs (upd a v 2))

def G0 : List (List ℕ) := [[1, 3, 9, 24], [0, 7, 16, 29], [10, 13, 17, 19], [0, 4, 16, 25], [3, 6, 12, 18], [12, 21, 22], [4, 10, 15, 26], [1, 11, 25], [10, 13, 26, 28], [0, 11, 24, 29], [2, 6, 8, 17, 27], [7, 9, 18, 24], [4, 5, 14, 15, 20], [2, 8, 16, 23], [12, 22, 27], [6, 12, 27], [1, 3, 13, 17, 21, 24, 29], [2, 10, 16, 26, 28], [4, 11, 20, 26], [2, 22, 27, 28], [12, 18, 21, 25], [5, 16, 20, 23], [5, 14, 19, 23], [13, 21, 22, 28], [0, 9, 11, 16], [3, 7, 20, 29], [6, 8, 17, 18], [10, 14, 15, 19], [8, 17, 19, 23], [1, 9, 16, 25]]

def E0 : List (ℕ × ℕ) := [(0, 1), (0, 3), (0, 9), (0, 24), (1, 7), (1, 16), (1, 29), (2, 10), (2, 13), (2, 17), (2, 19), (3, 4), (3, 16), (3, 25), (4, 6), (4, 12), (4, 18), (5, 12), (5, 21), (5, 22), (6, 10), (6, 15), (6, 26), (7, 11), (7, 25), (8, 10), (8, 13), (8, 26), (8, 28), (9, 11), (9, 24), (9, 29), (10, 17), (10, 27), (11, 18), (11, 24), (12, 14), (12, 15), (12, 20), (13, 16), (13, 23), (14, 22), (14, 27), (15, 27), (16, 17), (16, 21), (16, 24), (16, 29), (17, 26), (17, 28), (18, 20), (18, 26), (19, 22), (19, 27), (19, 28), (20, 21), (20, 25), (21, 23), (22, 23), (23, 28), (25, 29)]

theorem G0_chk : ((List.range 30).all fun v => (G0.getD v []).all fun u =>
    E0.contains (v, u) || E0.contains (u, v)) = true := by
  decide +kernel

theorem G0_edges : ∀ v u, u ∈ G0.getD v [] → (v, u) ∈ E0 ∨ (u, v) ∈ E0 := by
  intro v u hu
  have hv : v < 30 := by
    by_contra h
    rw [List.getD_eq_default _ _ (by simp [G0]; omega)] at hu
    simp at hu
  have h1 := G0_chk
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 hv)
  rw [List.all_eq_true] at h2
  simpa using h2 u hu

theorem bad_sound (col : ℕ → Fin 3) (hp : ∀ e ∈ E0, col e.1 ≠ col e.2)
    (a : ℕ → Option (Fin 3)) (hc : ∀ x c, a x = some c → c = col x) (v : ℕ)
    (h : bad G0 a v (col v) = true) : False := by
  unfold bad at h
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, hau⟩ := h
  have hcu := hc u _ (by simpa using hau)
  rcases G0_edges v u hu with he | he
  · exact hp _ he (by simp [hcu])
  · exact hp _ he (by simp [hcu])

theorem upd_ok (col : ℕ → Fin 3) (a : ℕ → Option (Fin 3)) (hc : ∀ x c, a x = some c → c = col x) (v : ℕ) :
    ∀ x c, upd a v (col v) x = some c → c = col x := by
  intro x c hx
  unfold upd at hx
  split_ifs at hx with h
  · subst h; exact (Option.some.inj hx).symm
  · exact hc x c hx

theorem sound (col : ℕ → Fin 3) (hp : ∀ e ∈ E0, col e.1 ≠ col e.2) :
    ∀ (vs : List ℕ) (a : ℕ → Option (Fin 3)), (∀ x c, a x = some c → c = col x) →
      noExt G0 vs a = true → False := by
  intro vs
  induction vs with
  | nil => intro a _ h; simp [noExt] at h
  | cons v vs ih =>
    intro a hc h
    have key : (bad G0 a v (col v) || noExt G0 vs (upd a v (col v))) = true := by
      simp only [noExt, Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      generalize hcv : col v = cv
      fin_cases cv
      · exact h0
      · exact h1
      · exact h2
    rw [Bool.or_eq_true] at key
    rcases key with hb | hn
    · exact bad_sound col hp a hc v hb
    · exact ih _ (upd_ok col a hc v) hn

theorem k00 : (bad G0 (upd (fun _ => none) 9 0) 24 0 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 0) 24 0)) = true := by
  decide +kernel

theorem k01 : (bad G0 (upd (fun _ => none) 9 0) 24 1 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 0) 24 1)) = true := by
  decide +kernel

theorem k02 : (bad G0 (upd (fun _ => none) 9 0) 24 2 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 0) 24 2)) = true := by
  decide +kernel

theorem k10 : (bad G0 (upd (fun _ => none) 9 1) 24 0 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 1) 24 0)) = true := by
  decide +kernel

theorem k11 : (bad G0 (upd (fun _ => none) 9 1) 24 1 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 1) 24 1)) = true := by
  decide +kernel

theorem k12 : (bad G0 (upd (fun _ => none) 9 1) 24 2 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 1) 24 2)) = true := by
  decide +kernel

theorem k20 : (bad G0 (upd (fun _ => none) 9 2) 24 0 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 2) 24 0)) = true := by
  decide +kernel

theorem k21 : (bad G0 (upd (fun _ => none) 9 2) 24 1 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 2) 24 1)) = true := by
  decide +kernel

theorem k22 : (bad G0 (upd (fun _ => none) 9 2) 24 2 || noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 2) 24 2)) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27364_aux

open PEqualNP.Outside.L_lib_27364_aux in
theorem PEqualNP.Outside.L_lib_27364 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 3), (0, 9), (0, 24), (1, 7), (1, 16), (1, 29), (2, 10), (2, 13), (2, 17), (2, 19), (3, 4), (3, 16), (3, 25), (4, 6), (4, 12), (4, 18), (5, 12), (5, 21), (5, 22), (6, 10), (6, 15), (6, 26), (7, 11), (7, 25), (8, 10), (8, 13), (8, 26), (8, 28), (9, 11), (9, 24), (9, 29), (10, 17), (10, 27), (11, 18), (11, 24), (12, 14), (12, 15), (12, 20), (13, 16), (13, 23), (14, 22), (14, 27), (15, 27), (16, 17), (16, 21), (16, 24), (16, 29), (17, 26), (17, 28), (18, 20), (18, 26), (19, 22), (19, 27), (19, 28), (20, 21), (20, 25), (21, 23), (22, 23), (23, 28), (25, 29)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hall : ∀ i j : Fin 3, (bad G0 (upd (fun _ => none) 9 i) 24 j ||
      noExt G0 [11, 0, 16, 29, 1, 3, 25, 7, 17, 10, 2, 13, 8, 28, 23, 21, 19, 26, 18, 20, 6, 4, 12, 27, 15, 22, 5, 14] (upd (upd (fun _ => none) 9 i) 24 j)) = true := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [k00, k01, k02, k10, k11, k12, k20, k21, k22]
  have h0 : ∀ x c, (fun _ => (none : Option (Fin 3))) x = some c → c = col x := by
    intro x c hx; simp at hx
  have key := hall (col 9) (col 24)
  rw [Bool.or_eq_true] at key
  rcases key with hb | hn
  · exact bad_sound col h _ (upd_ok col _ h0 9) 24 hb
  · exact sound col h _ _ (upd_ok col _ (upd_ok col _ h0 9) 24) hn
