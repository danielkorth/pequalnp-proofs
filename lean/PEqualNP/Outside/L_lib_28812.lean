import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28812_aux

inductive Tr
  | leaf (P : List ℕ) (a : ℕ) (Q : List ℕ) (b : ℕ)
  | exh (v : ℕ)
  | node (v w : ℕ) (t1 t2 : Tr)

def nxt (len a k : ℕ) : ℕ := if k + 1 < len then k + 1 else a

theorem nxt_lt (len a k : ℕ) (ha : a < len) (_hk : k < len) : nxt len a k < len := by
  unfold nxt; split_ifs <;> omega

theorem iter_lt (len a : ℕ) (ha : a < len) (h0 : 0 < len) : ∀ i : ℕ, (nxt len a)^[i] 0 < len := by
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [Function.iterate_succ_apply']; exact nxt_lt len a _ ha ih

theorem walk_mem (L : List ℕ) (a : ℕ) (ha : a < L.length) (i : ℕ) :
    L.getD ((nxt L.length a)^[i] 0) 0 ∈ L := by
  have := iter_lt L.length a ha (by omega) i
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

def lassoOK (G : List (ℕ × ℕ)) (L : List ℕ) (a : ℕ) : Bool :=
  decide (a < L.length) &&
    (List.range L.length).all (fun k => G.contains (L.getD k 0, L.getD (nxt L.length a k) 0))

def chk (N : List (List ℕ)) (n u z : ℕ) : Tr → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf P a Q b, G, _ => lassoOK G P a && lassoOK G Q b && P.head? == some u && Q.head? == some z &&
      P.all (fun x => !Q.contains x)
  | .exh v, _, X => decide (v < n) && decide ((N.getD v []).length ≤ 2) &&
      (List.range n).all (fun w => w == v || (N.getD v []).contains w || X.contains (v, w))
  | .node v w t1 t2, G, X => chk N n u z t1 ((v, w) :: G) X && chk N n u z t2 G ((v, w) :: X)

theorem lasso_walk (M : List (List ℕ)) (G : List (ℕ × ℕ)) (hG : ∀ e ∈ G, e.2 ∈ M.getD e.1 [])
    (L : List ℕ) (a : ℕ) (h : lassoOK G L a = true) (i : ℕ) :
    L.getD ((nxt L.length a)^[i + 1] 0) 0 ∈ M.getD (L.getD ((nxt L.length a)^[i] 0) 0) [] := by
  simp only [lassoOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨ha, hall⟩ := h
  rw [Function.iterate_succ_apply']
  exact hG _ (hall _ (iter_lt L.length a ha (by omega) i))

theorem exh_false (N M : List (List ℕ)) (n v : ℕ) (X : List (ℕ × ℕ))
    (hX : ∀ e ∈ X, e.2 ∉ M.getD e.1 []) (hM : ∀ w ∈ M.getD v [], w < n ∧ w ≠ v)
    (h3 : 3 ≤ (M.getD v []).toFinset.card)
    (h : ((List.range n).all (fun w => w == v || (N.getD v []).contains w || X.contains (v, w))) = true)
    (hl : (N.getD v []).length ≤ 2) : False := by
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hwn, hwv⟩ := hM w hw
    rw [List.all_eq_true] at h
    have := h w (List.mem_range.2 hwn)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with (h1 | h1) | h1
    · exact absurd h1 hwv
    · exact h1
    · exact absurd hw (hX _ h1)
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le (N.getD v [])
  omega

theorem head_getD (L : List ℕ) (u : ℕ) (h : (L.head? == some u) = true) : L.getD 0 0 = u := by
  cases L with
  | nil => simp at h
  | cons x L => simpa using h

theorem sound (N M : List (List ℕ)) (n u z : ℕ)
    (hM : ∀ v, v < n → (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ (T : Tr) (G X : List (ℕ × ℕ)), chk N n u z T G X = true → (∀ e ∈ G, e.2 ∈ M.getD e.1 []) →
      (∀ e ∈ X, e.2 ∉ M.getD e.1 []) →
      ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = z ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro T
  induction T with
  | leaf P a Q b =>
    intro G X h hG _
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hP, hQ⟩, hu⟩, hz⟩, hd⟩ := h
    have haP : a < P.length := by
      simp only [lassoOK, Bool.and_eq_true, decide_eq_true_eq] at hP; exact hP.1
    have hbQ : b < Q.length := by
      simp only [lassoOK, Bool.and_eq_true, decide_eq_true_eq] at hQ; exact hQ.1
    refine ⟨fun i => P.getD ((nxt P.length a)^[i] 0) 0, fun i => Q.getD ((nxt Q.length b)^[i] 0) 0,
      head_getD P u hu, head_getD Q z hz, fun i => ⟨lasso_walk M G hG P a hP i, lasso_walk M G hG Q b hQ i⟩, ?_⟩
    intro i j hij
    have h1 := walk_mem P a haP i
    have h2 := walk_mem Q b hbQ j
    rw [List.all_eq_true] at hd
    have h3 := hd _ h1
    simp only at hij
    rw [hij] at h3
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h3
    have h4 : Q.contains (Q.getD ((nxt Q.length b)^[j] 0) 0) = true := List.contains_iff_mem.2 h2
    rw [h3] at h4
    exact Bool.false_ne_true h4
  | exh v =>
    intro G X h _ hX
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, hl⟩, hall⟩ := h
    exact (exh_false N M n v X hX (hM v hv).1 (hM v hv).2 hall hl).elim
  | node v w t1 t2 ih1 ih2 =>
    intro G X h hG hX
    simp only [chk, Bool.and_eq_true] at h
    by_cases hw : w ∈ M.getD v []
    · refine ih1 _ _ h.1 ?_ hX
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hw
      · exact hG e he
    · refine ih2 _ _ h.2 hG ?_
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hw
      · exact hX e he

def N0 : List (List ℕ) := [[1, 4], [2, 9], [3, 10], [5, 6], [1, 2], [6, 7], [7, 8], [0, 1], [0, 7], [2, 3], [3, 5]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 4), (1, 2), (1, 9), (2, 3), (2, 10), (3, 5), (3, 6), (4, 1), (4, 2), (5, 6), (5, 7), (6, 7), (6, 8), (7, 0), (7, 1), (8, 0), (8, 7), (9, 2), (9, 3), (10, 3), (10, 5)]

def T0 : Tr :=
(.node 0 2 (.node 5 0 (.leaf [4, 1, 9, 3, 6, 7] 1 [8, 0, 2, 10, 5] 1)
 (.node 5 1 (.node 7 2 (.leaf [4, 2, 10, 5, 7] 1 [8, 0, 1, 9, 3, 6] 0)
 (.node 7 3 (.leaf [4, 1, 2, 10, 5] 1 [8, 7, 3, 6] 1)
 (.node 7 4 (.leaf [4, 2, 10, 5, 7] 0 [8, 0, 1, 9, 3, 6] 0)
 (.node 7 5 (.leaf [4, 2, 10, 5, 7] 3 [8, 0, 1, 9, 3, 6] 0)
 (.node 7 6 (.leaf [4, 1, 2, 3, 5] 1 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 1, 2, 3, 5] 1 [8, 7] 0)
 (.node 7 9 (.leaf [4, 1, 2, 10, 5] 1 [8, 7, 9, 3, 6] 1)
 (.node 7 10 (.leaf [4, 2, 10, 5, 7] 2 [8, 0, 1, 9, 3, 6] 0)
 (.exh 7)))))))))
 (.node 5 2 (.leaf [4, 1, 9, 3, 6, 7] 1 [8, 0, 2, 10, 5] 2)
 (.node 5 3 (.node 9 0 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9] 1)
 (.node 9 1 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9] 2)
 (.node 9 4 (.leaf [4, 1, 9] 0 [8, 0, 2, 3, 5] 3)
 (.node 9 5 (.leaf [4, 1, 9, 5, 7] 1 [8, 0, 2, 3, 6] 0)
 (.node 9 6 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 6, 7] 1)
 (.node 9 7 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 7] 1)
 (.node 9 8 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9] 0)
 (.node 9 10 (.leaf [4, 1, 9, 10, 5, 7] 1 [8, 0, 2, 3, 6] 0)
 (.exh 9)))))))))
 (.node 5 4 (.leaf [4, 2, 10, 5] 0 [8, 0, 1, 9, 3, 6, 7] 1)
 (.node 5 8 (.leaf [4, 1, 9, 3, 6, 7] 1 [8, 0, 2, 10, 5] 0)
 (.node 5 9 (.node 1 0 (.leaf [4, 2, 3, 5, 9] 1 [8, 0, 1] 1)
 (.node 1 3 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 2, 10, 5, 9] 2)
 (.node 1 4 (.leaf [4, 1] 0 [8, 0, 2, 3, 5, 6, 7] 1)
 (.node 1 5 (.leaf [4, 1, 5, 7] 1 [8, 0, 2, 3, 6] 0)
 (.node 1 6 (.leaf [4, 1, 6, 7] 1 [8, 0, 2, 3, 5, 9] 2)
 (.node 1 7 (.leaf [4, 1, 7] 1 [8, 0, 2, 3, 5, 6] 0)
 (.node 1 8 (.leaf [4, 2, 3, 5, 9] 1 [8, 0, 1] 0)
 (.node 1 10 (.leaf [4, 1, 10, 5, 7] 1 [8, 0, 2, 3, 6] 0)
 (.exh 1)))))))))
 (.node 5 10 (.leaf [4, 1, 9, 3, 6, 7] 1 [8, 0, 2, 10, 5] 3)
 (.exh 5)))))))))
 (.node 0 3 (.leaf [4, 1, 2, 10, 5, 7] 1 [8, 0, 3, 6] 0)
 (.node 0 5 (.node 3 0 (.node 6 0 (.node 8 1 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 1, 9, 3, 6] 0)
 (.node 8 2 (.leaf [4, 1, 9, 3, 0] 1 [8, 2, 10, 5, 6] 0)
 (.node 8 3 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 3, 6] 0)
 (.node 8 4 (.node 9 0 (.node 5 0 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 5] 1)
 (.node 5 1 (.node 7 2 (.leaf [4, 2, 3, 5, 7] 1 [8, 0, 1, 9] 1)
 (.node 7 3 (.leaf [4, 2, 3, 5, 7] 2 [8, 0, 1, 9] 1)
 (.node 7 4 (.leaf [4, 2, 3, 5, 7] 0 [8, 0, 1, 9] 1)
 (.node 7 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 5, 6] 1)
 (.node 7 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 2, 3, 0] 0 [8, 7] 0)
 (.node 7 9 (.leaf [4, 1, 2, 10, 5] 1 [8, 7, 9, 3, 6] 1)
 (.node 7 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 10, 5, 6] 1)
 (.exh 7)))))))))
 (.node 5 2 (.leaf [4, 2, 3, 5] 1 [8, 0, 1, 9] 1)
 (.node 5 3 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9] 1)
 (.node 5 4 (.leaf [4, 2, 3, 5] 0 [8, 0, 1, 9] 1)
 (.node 5 8 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 5] 0)
 (.node 5 9 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 5, 9] 1)
 (.node 5 10 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 5, 10] 2)
 (.exh 5)))))))))
 (.node 9 1 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 2)
 (.node 9 4 (.leaf [4, 1, 9] 0 [8, 0, 5, 6] 1)
 (.node 9 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 5, 6] 1)
 (.node 9 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 6] 1)
 (.node 9 7 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 1)
 (.node 9 8 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 0)
 (.node 9 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 10, 5, 6] 1)
 (.exh 9)))))))))
 (.node 8 5 (.leaf [4, 2, 3, 0] 0 [8, 5, 6] 0)
 (.node 8 6 (.leaf [4, 2, 3, 0] 0 [8, 6] 0)
 (.node 8 9 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 9, 3, 6] 0)
 (.node 8 10 (.leaf [4, 2, 3, 0] 0 [8, 10, 5, 6] 0)
 (.exh 8)))))))))
 (.node 6 1 (.leaf [4, 1, 2, 3, 6] 1 [8, 0, 5, 7] 1)
 (.node 6 2 (.leaf [4, 2, 3, 6] 1 [8, 0, 5, 7] 1)
 (.node 6 3 (.leaf [4, 2, 3, 6] 2 [8, 0, 5, 7] 1)
 (.node 6 4 (.leaf [4, 2, 3, 6] 0 [8, 0, 5, 7] 1)
 (.node 6 5 (.leaf [4, 2, 10, 5, 6] 3 [8, 0, 1, 9, 3] 1)
 (.node 6 9 (.leaf [4, 1, 9, 3, 6] 2 [8, 0, 5, 7] 1)
 (.node 6 10 (.leaf [4, 2, 3, 6, 10] 2 [8, 0, 5, 7] 1)
 (.exh 6)))))))))
 (.node 3 1 (.leaf [4, 1, 2, 3] 1 [8, 0, 5, 6, 7] 1)
 (.node 3 2 (.leaf [4, 2, 3] 1 [8, 0, 5, 6, 7] 1)
 (.node 3 4 (.leaf [4, 2, 3] 0 [8, 0, 5, 6, 7] 1)
 (.node 3 7 (.leaf [4, 1, 2, 3, 7] 1 [8, 0, 5, 6] 0)
 (.node 3 8 (.node 6 0 (.leaf [4, 2, 10, 5, 6, 0] 0 [8, 7, 1, 9, 3] 0)
 (.node 6 1 (.leaf [4, 1, 2, 3, 6] 1 [8, 0, 5, 7] 1)
 (.node 6 2 (.leaf [4, 2, 3, 6] 1 [8, 0, 5, 7] 1)
 (.node 6 3 (.leaf [4, 2, 3, 6] 2 [8, 0, 5, 7] 1)
 (.node 6 4 (.leaf [4, 2, 3, 6] 0 [8, 0, 5, 7] 1)
 (.node 6 5 (.leaf [4, 2, 10, 5, 6] 3 [8, 0, 1, 9, 3] 0)
 (.node 6 9 (.leaf [4, 1, 9, 3, 6] 2 [8, 0, 5, 7] 1)
 (.node 6 10 (.leaf [4, 2, 3, 6, 10] 2 [8, 0, 5, 7] 1)
 (.exh 6)))))))))
 (.node 3 9 (.leaf [4, 1, 9, 3] 2 [8, 0, 5, 6, 7] 1)
 (.node 3 10 (.leaf [4, 2, 3, 10] 2 [8, 0, 5, 6, 7] 1)
 (.exh 3)))))))))
 (.node 0 6 (.leaf [4, 1, 2, 3, 5, 7] 1 [8, 0, 6] 0)
 (.node 0 7 (.node 5 0 (.leaf [4, 2, 10, 5, 0] 0 [8, 7, 1, 9, 3, 6] 1)
 (.node 5 1 (.leaf [4, 1, 2, 3, 5] 1 [8, 0, 7] 1)
 (.node 5 2 (.leaf [4, 2, 3, 5] 1 [8, 0, 7] 1)
 (.node 5 3 (.leaf [4, 2, 3, 5] 2 [8, 0, 7] 1)
 (.node 5 4 (.leaf [4, 2, 3, 5] 0 [8, 0, 7] 1)
 (.node 5 8 (.node 6 0 (.node 3 0 (.node 8 1 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 1, 9, 3, 6] 0)
 (.node 8 2 (.leaf [4, 1, 9, 3, 0] 1 [8, 2, 10, 5, 6] 0)
 (.node 8 3 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 3, 6] 0)
 (.node 8 4 (.node 9 0 (.node 7 2 (.leaf [4, 2, 3, 5, 7] 1 [8, 0, 1, 9] 1)
 (.node 7 3 (.leaf [4, 2, 3, 5, 7] 2 [8, 0, 1, 9] 1)
 (.node 7 4 (.leaf [4, 2, 3, 5, 7] 0 [8, 0, 1, 9] 1)
 (.node 7 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 5, 6] 1)
 (.node 7 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 2, 3, 0] 0 [8, 7] 0)
 (.node 7 9 (.node 1 0 (.leaf [4, 1, 0] 1 [8, 7, 9, 2, 3, 5, 6] 1)
 (.node 1 3 (.leaf [4, 1, 3, 0] 1 [8, 7, 9, 2, 10, 5, 6] 1)
 (.node 1 4 (.leaf [4, 1] 0 [8, 0, 7] 1)
 (.node 1 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 5, 6] 1)
 (.node 1 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 6] 1)
 (.node 1 7 (.leaf [4, 2, 3, 0] 0 [8, 7, 1] 1)
 (.node 1 8 (.leaf [4, 2, 3, 0] 0 [8, 7, 1] 0)
 (.node 1 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 10, 5, 6] 1)
 (.exh 1)))))))))
 (.node 7 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 10, 5, 6] 1)
 (.exh 7)))))))))
 (.node 9 1 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 2)
 (.node 9 4 (.leaf [4, 1, 9] 0 [8, 0, 7] 1)
 (.node 9 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 5, 6] 1)
 (.node 9 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 6] 1)
 (.node 9 7 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 1)
 (.node 9 8 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 0)
 (.node 9 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 10, 5, 6] 1)
 (.exh 9)))))))))
 (.node 8 5 (.leaf [4, 2, 3, 0] 0 [8, 5, 6] 0)
 (.node 8 6 (.leaf [4, 2, 3, 0] 0 [8, 6] 0)
 (.node 8 9 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 9, 3, 6] 0)
 (.node 8 10 (.leaf [4, 2, 3, 0] 0 [8, 10, 5, 6] 0)
 (.exh 8)))))))))
 (.node 3 1 (.leaf [4, 1, 2, 3] 1 [8, 0, 7] 1)
 (.node 3 2 (.leaf [4, 2, 3] 1 [8, 0, 7] 1)
 (.node 3 4 (.leaf [4, 2, 3] 0 [8, 0, 7] 1)
 (.node 3 7 (.leaf [4, 2, 10, 5, 6, 0] 0 [8, 7, 1, 9, 3] 1)
 (.node 3 8 (.leaf [4, 2, 10, 5, 6, 0] 0 [8, 7, 1, 9, 3] 0)
 (.node 3 9 (.leaf [4, 1, 9, 3] 2 [8, 0, 7] 1)
 (.node 3 10 (.leaf [4, 2, 3, 10] 2 [8, 0, 7] 1)
 (.exh 3)))))))))
 (.node 6 1 (.leaf [4, 1, 2, 3, 6] 1 [8, 0, 7] 1)
 (.node 6 2 (.leaf [4, 2, 3, 6] 1 [8, 0, 7] 1)
 (.node 6 3 (.leaf [4, 2, 3, 6] 2 [8, 0, 7] 1)
 (.node 6 4 (.leaf [4, 2, 3, 6] 0 [8, 0, 7] 1)
 (.node 6 5 (.leaf [4, 2, 3, 5, 6] 3 [8, 0, 7] 1)
 (.node 6 9 (.leaf [4, 1, 9, 3, 6] 2 [8, 0, 7] 1)
 (.node 6 10 (.leaf [4, 2, 3, 6, 10] 2 [8, 0, 7] 1)
 (.exh 6)))))))))
 (.node 5 9 (.leaf [4, 1, 9, 3, 5] 2 [8, 0, 7] 1)
 (.node 5 10 (.leaf [4, 2, 10, 5] 2 [8, 0, 1, 9, 3, 6, 7] 1)
 (.exh 5)))))))))
 (.node 0 8 (.leaf [4, 1, 2, 3, 5, 7] 1 [8, 0] 0)
 (.node 0 9 (.leaf [4, 1, 2, 10, 5, 7] 1 [8, 0, 9, 3, 6] 0)
 (.node 0 10 (.node 2 0 (.leaf [4, 2, 0] 0 [8, 7, 1, 9, 3, 5, 6] 1)
 (.node 2 1 (.leaf [4, 1, 2] 1 [8, 0, 10, 3, 5, 6, 7] 1)
 (.node 2 4 (.leaf [4, 2] 0 [8, 0, 1, 9, 3, 5, 6, 7] 1)
 (.node 2 5 (.leaf [4, 1, 2, 5, 7] 1 [8, 0, 10, 3, 6] 0)
 (.node 2 6 (.node 3 0 (.leaf [4, 1, 2, 6, 7] 1 [8, 0, 10, 3] 1)
 (.node 3 1 (.leaf [4, 1, 2, 3] 1 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 2 (.leaf [4, 2, 3] 1 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 4 (.leaf [4, 2, 3] 0 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 7 (.leaf [4, 1, 2, 3, 7] 1 [8, 0, 10, 5, 6] 0)
 (.node 3 8 (.leaf [4, 1, 2, 6, 7] 1 [8, 0, 10, 3] 0)
 (.node 3 9 (.leaf [4, 1, 2, 6, 7] 1 [8, 0, 10, 3, 9] 3)
 (.node 3 10 (.leaf [4, 1, 2, 6, 7] 1 [8, 0, 10, 3] 2)
 (.exh 3)))))))))
 (.node 2 7 (.leaf [4, 1, 2, 7] 1 [8, 0, 10, 3, 5, 6] 0)
 (.node 2 8 (.node 3 0 (.node 6 0 (.node 8 1 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 1, 9, 3, 6] 0)
 (.node 8 2 (.leaf [4, 1, 9, 3, 0] 1 [8, 2] 0)
 (.node 8 3 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 3, 6] 0)
 (.node 8 4 (.node 9 0 (.node 5 0 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 10, 5] 1)
 (.node 5 1 (.node 7 2 (.leaf [4, 2, 3, 5, 7] 1 [8, 0, 1, 9] 1)
 (.node 7 3 (.leaf [4, 2, 3, 5, 7] 2 [8, 0, 1, 9] 1)
 (.node 7 4 (.leaf [4, 2, 3, 5, 7] 0 [8, 0, 1, 9] 1)
 (.node 7 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 5, 6] 1)
 (.node 7 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 2, 3, 0] 0 [8, 7] 0)
 (.node 7 9 (.leaf [4, 1, 2, 10, 5] 1 [8, 7, 9, 3, 6] 1)
 (.node 7 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 10, 5, 6] 1)
 (.exh 7)))))))))
 (.node 5 2 (.leaf [4, 2, 3, 5] 1 [8, 0, 1, 9] 1)
 (.node 5 3 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9] 1)
 (.node 5 4 (.leaf [4, 2, 3, 5] 0 [8, 0, 1, 9] 1)
 (.node 5 8 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 10, 5] 0)
 (.node 5 9 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 10, 5, 9] 1)
 (.node 5 10 (.leaf [4, 1, 2, 3, 6, 7] 1 [8, 0, 10, 5] 2)
 (.exh 5)))))))))
 (.node 9 1 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 2)
 (.node 9 4 (.leaf [4, 1, 9] 0 [8, 0, 10, 3] 1)
 (.node 9 5 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 5, 6] 1)
 (.node 9 6 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 6] 1)
 (.node 9 7 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 1)
 (.node 9 8 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9] 0)
 (.node 9 10 (.leaf [4, 2, 3, 0] 0 [8, 7, 1, 9, 10, 5, 6] 1)
 (.exh 9)))))))))
 (.node 8 5 (.leaf [4, 2, 3, 0] 0 [8, 5, 6] 0)
 (.node 8 6 (.leaf [4, 2, 3, 0] 0 [8, 6] 0)
 (.node 8 9 (.leaf [4, 2, 10, 5, 7, 0] 0 [8, 9, 3, 6] 0)
 (.node 8 10 (.leaf [4, 2, 3, 0] 0 [8, 10, 5, 6] 0)
 (.exh 8)))))))))
 (.node 6 1 (.leaf [4, 1, 2, 3, 6] 1 [8, 0, 10, 5, 7] 1)
 (.node 6 2 (.leaf [4, 2, 3, 6] 1 [8, 0, 10, 5, 7] 1)
 (.node 6 3 (.leaf [4, 2, 3, 6] 2 [8, 0, 10, 5, 7] 1)
 (.node 6 4 (.leaf [4, 2, 3, 6] 0 [8, 0, 10, 5, 7] 1)
 (.node 6 5 (.leaf [4, 2, 10, 5, 6] 3 [8, 0, 1, 9, 3] 1)
 (.node 6 9 (.leaf [4, 1, 9, 3, 6] 2 [8, 0, 10, 5, 7] 1)
 (.node 6 10 (.leaf [4, 2, 10, 5, 6] 2 [8, 0, 1, 9, 3] 1)
 (.exh 6)))))))))
 (.node 3 1 (.leaf [4, 1, 2, 3] 1 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 2 (.leaf [4, 2, 3] 1 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 4 (.leaf [4, 2, 3] 0 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 7 (.leaf [4, 1, 2, 3, 7] 1 [8, 0, 10, 5, 6] 0)
 (.node 3 8 (.node 6 0 (.leaf [4, 2, 10, 5, 6, 0] 0 [8, 7, 1, 9, 3] 0)
 (.node 6 1 (.leaf [4, 1, 2, 3, 6] 1 [8, 0, 10, 5, 7] 1)
 (.node 6 2 (.leaf [4, 2, 3, 6] 1 [8, 0, 10, 5, 7] 1)
 (.node 6 3 (.leaf [4, 2, 3, 6] 2 [8, 0, 10, 5, 7] 1)
 (.node 6 4 (.leaf [4, 2, 3, 6] 0 [8, 0, 10, 5, 7] 1)
 (.node 6 5 (.leaf [4, 2, 10, 5, 6] 3 [8, 0, 1, 9, 3] 0)
 (.node 6 9 (.leaf [4, 1, 9, 3, 6] 2 [8, 0, 10, 5, 7] 1)
 (.node 6 10 (.leaf [4, 2, 10, 5, 6] 2 [8, 0, 1, 9, 3] 0)
 (.exh 6)))))))))
 (.node 3 9 (.leaf [4, 1, 9, 3] 2 [8, 0, 10, 5, 6, 7] 1)
 (.node 3 10 (.node 9 0 (.leaf [4, 2, 3, 10] 2 [8, 0, 1, 9] 1)
 (.node 9 1 (.leaf [4, 1, 9] 1 [8, 0, 10, 3, 5, 6, 7] 1)
 (.node 9 4 (.leaf [4, 1, 9] 0 [8, 0, 10, 3, 5, 6, 7] 1)
 (.node 9 5 (.leaf [4, 1, 9, 5, 7] 1 [8, 0, 10, 3, 6] 0)
 (.node 9 6 (.leaf [4, 1, 9, 6, 7] 1 [8, 0, 10, 3] 2)
 (.node 9 7 (.leaf [4, 1, 9, 7] 1 [8, 0, 10, 3, 5, 6] 0)
 (.node 9 8 (.leaf [4, 2, 3, 10] 2 [8, 0, 1, 9] 0)
 (.node 9 10 (.node 1 0 (.leaf [4, 2, 3, 10] 2 [8, 0, 1] 1)
 (.node 1 3 (.node 7 2 (.leaf [4, 1, 3, 10] 2 [8, 7, 2] 0)
 (.node 7 3 (.node 4 0 (.leaf [4, 0] 0 [8, 7, 1, 2, 3, 5, 6] 1)
 (.node 4 3 (.leaf [4, 3, 5, 7] 1 [8, 0, 1, 2] 0)
 (.node 4 5 (.leaf [4, 5, 7, 3] 1 [8, 0, 1, 2] 0)
 (.node 4 6 (.leaf [4, 6, 7, 3] 1 [8, 0, 1, 2] 0)
 (.node 4 7 (.leaf [4, 7, 3, 5] 1 [8, 0, 1, 2] 0)
 (.node 4 8 (.node 5 0 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 10, 5] 1)
 (.node 5 1 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 2)
 (.node 5 2 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 10, 5, 2] 0)
 (.node 5 3 (.node 10 0 (.leaf [4, 1, 3, 5] 2 [8, 0, 10] 1)
 (.node 10 1 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10] 2)
 (.node 10 2 (.leaf [4, 1, 3, 5] 2 [8, 0, 10, 2] 0)
 (.node 10 4 (.leaf [4, 2, 10] 0 [8, 0, 1, 3, 5] 3)
 (.node 10 6 (.leaf [4, 1, 3, 5] 2 [8, 0, 10, 6, 7] 1)
 (.node 10 7 (.leaf [4, 1, 3, 5] 2 [8, 0, 10, 7] 1)
 (.node 10 8 (.leaf [4, 1, 3, 5] 2 [8, 0, 10] 0)
 (.node 10 9 (.leaf [4, 1, 3, 5] 2 [8, 0, 10, 9, 2] 0)
 (.exh 10)))))))))
 (.node 5 4 (.leaf [4, 2, 10, 5] 0 [8, 0, 1, 3, 6, 7] 1)
 (.node 5 8 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 10, 5] 0)
 (.node 5 9 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 10, 5, 9, 2] 0)
 (.node 5 10 (.leaf [4, 1, 3, 6, 7] 1 [8, 0, 10, 5] 2)
 (.exh 5)))))))))
 (.node 4 9 (.leaf [4, 9, 3, 5, 7] 2 [8, 0, 1, 2] 0)
 (.node 4 10 (.leaf [4, 10, 3] 1 [8, 0, 1, 2] 0)
 (.exh 4)))))))))
 (.node 7 4 (.leaf [4, 2, 10, 5, 7] 0 [8, 0, 1, 3, 6] 0)
 (.node 7 5 (.leaf [4, 1, 3, 10] 2 [8, 7, 5, 6] 1)
 (.node 7 6 (.leaf [4, 1, 3, 10] 2 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 1, 3, 10] 2 [8, 7] 0)
 (.node 7 9 (.leaf [4, 1, 3, 10] 2 [8, 7, 9, 2] 0)
 (.node 7 10 (.leaf [4, 2, 10, 5, 7] 2 [8, 0, 1, 3, 6] 0)
 (.exh 7)))))))))
 (.node 1 4 (.leaf [4, 1] 0 [8, 0, 10, 3, 5, 6, 7] 1)
 (.node 1 5 (.leaf [4, 1, 5, 7] 1 [8, 0, 10, 3, 6] 0)
 (.node 1 6 (.leaf [4, 1, 6, 7] 1 [8, 0, 10, 3] 2)
 (.node 1 7 (.leaf [4, 1, 7] 1 [8, 0, 10, 3, 5, 6] 0)
 (.node 1 8 (.leaf [4, 2, 3, 10] 2 [8, 0, 1] 0)
 (.node 1 10 (.node 7 2 (.leaf [4, 1, 10, 3] 2 [8, 7, 2] 0)
 (.node 7 3 (.node 4 0 (.leaf [4, 0] 0 [8, 7, 1, 2, 3, 5, 6] 1)
 (.node 4 3 (.leaf [4, 3, 5, 7] 1 [8, 0, 1, 2] 0)
 (.node 4 5 (.leaf [4, 5, 7, 3] 1 [8, 0, 1, 2] 0)
 (.node 4 6 (.leaf [4, 6, 7, 3] 1 [8, 0, 1, 2] 0)
 (.node 4 7 (.leaf [4, 7, 3, 5] 1 [8, 0, 1, 2] 0)
 (.node 4 8 (.node 5 0 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 1)
 (.node 5 1 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 2)
 (.node 5 2 (.leaf [4, 1, 9, 3, 6, 7] 1 [8, 0, 10, 5, 2] 0)
 (.node 5 3 (.node 10 0 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10] 1)
 (.node 10 1 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10] 2)
 (.node 10 2 (.leaf [4, 1, 9, 3, 5] 3 [8, 0, 10, 2] 0)
 (.node 10 4 (.leaf [4, 1, 10] 0 [8, 7, 3, 5] 2)
 (.node 10 6 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10, 6, 7] 1)
 (.node 10 7 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10, 7] 1)
 (.node 10 8 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10] 0)
 (.node 10 9 (.leaf [4, 2, 3, 5] 2 [8, 0, 1, 9, 10] 3)
 (.exh 10)))))))))
 (.node 5 4 (.leaf [4, 1, 10, 5] 0 [8, 7, 3, 6] 1)
 (.node 5 8 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 0)
 (.node 5 9 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 3)
 (.node 5 10 (.leaf [4, 2, 3, 6, 7] 2 [8, 0, 1, 9, 10, 5] 4)
 (.exh 5)))))))))
 (.node 4 9 (.leaf [4, 9, 3, 5, 7] 2 [8, 0, 1, 2] 0)
 (.node 4 10 (.leaf [4, 10, 3] 1 [8, 0, 1, 2] 0)
 (.exh 4)))))))))
 (.node 7 4 (.leaf [4, 2, 10, 5, 7] 0 [8, 0, 1, 9, 3, 6] 0)
 (.node 7 5 (.leaf [4, 1, 10, 3] 2 [8, 7, 5, 6] 1)
 (.node 7 6 (.leaf [4, 1, 10, 3] 2 [8, 7, 6] 1)
 (.node 7 8 (.leaf [4, 1, 10, 3] 2 [8, 7] 0)
 (.node 7 9 (.leaf [4, 1, 10, 3] 2 [8, 7, 9, 2] 0)
 (.node 7 10 (.leaf [4, 2, 10, 5, 7] 2 [8, 0, 1, 9, 3, 6] 0)
 (.exh 7)))))))))
 (.exh 1)))))))))
 (.exh 9)))))))))
 (.exh 3)))))))))
 (.node 2 9 (.leaf [4, 2, 9] 1 [8, 0, 10, 3, 5, 6, 7] 1)
 (.exh 2)))))))))
 (.exh 0)))))))))

theorem T0_ok : chk N0 11 4 8 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28812_aux

open PEqualNP.Outside.L_lib_28812_aux in
theorem PEqualNP.Outside.L_lib_28812 : (
  let N : List (List ℕ) := [[1, 4], [2, 9], [3, 10], [5, 6], [1, 2], [6, 7], [7, 8], [0, 1], [0, 7], [2, 3], [3, 5]]
  ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 11 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 11 4 8 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
