import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28973_aux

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

def N0 : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]

def G0 : List (ℕ × ℕ) := [(0, 5), (0, 6), (1, 2), (1, 3), (2, 7), (2, 8), (3, 0), (3, 4), (4, 0), (4, 9), (5, 1), (5, 2), (5, 6), (6, 1), (6, 2), (7, 3), (7, 4), (7, 8), (8, 3), (8, 4), (9, 0), (9, 1)]

def T0 : Tr :=
(.node 3 1 (.leaf [1, 3] 0 [8, 4, 0, 5, 2, 7] 1)
 (.node 3 2 (.node 1 0 (.leaf [1, 0, 5] 0 [8, 3, 2, 7] 1)
 (.node 1 4 (.leaf [1, 4, 0, 5] 0 [8, 3, 2, 7] 1)
 (.node 1 5 (.leaf [1, 5] 0 [8, 3, 0, 6, 2, 7] 1)
 (.node 1 6 (.leaf [1, 6] 0 [8, 3, 0, 5, 2, 7] 1)
 (.node 1 7 (.leaf [1, 7, 4, 0, 5] 0 [8, 3, 2] 0)
 (.node 1 8 (.node 6 0 (.leaf [1, 2, 7, 3] 1 [8, 4, 0, 5, 6] 2)
 (.node 6 3 (.leaf [1, 2, 7, 4, 9] 0 [8, 3, 0, 5, 6] 1)
 (.node 6 4 (.leaf [1, 2, 7, 3] 1 [8, 4, 0, 5, 6] 1)
 (.node 6 5 (.leaf [1, 2, 7, 3] 1 [8, 4, 0, 5, 6] 3)
 (.node 6 7 (.node 9 2 (.leaf [1, 3, 0, 5] 0 [8, 4, 9, 2, 7] 1)
 (.node 9 3 (.node 2 0 (.leaf [1, 2, 0, 5] 0 [8, 3, 4, 9] 1)
 (.node 2 1 (.leaf [1, 2] 0 [8, 3, 0, 5, 6, 7] 1)
 (.node 2 3 (.leaf [1, 2, 3] 1 [8, 4, 0, 5, 6, 7] 1)
 (.node 2 4 (.leaf [1, 2, 4, 9] 0 [8, 3, 0, 5, 6, 7] 1)
 (.node 2 5 (.leaf [1, 2, 5] 0 [8, 3, 0, 6, 7] 1)
 (.node 2 6 (.leaf [1, 2, 6] 0 [8, 3, 4, 9] 1)
 (.node 2 9 (.leaf [1, 2, 9] 0 [8, 3, 0, 5, 6, 7] 1)
 (.exh 2))))))))
 (.node 9 4 (.leaf [1, 3, 0, 5] 0 [8, 4, 9] 1)
 (.node 9 5 (.leaf [1, 3, 0, 6] 0 [8, 4, 9, 5, 2, 7] 1)
 (.node 9 6 (.leaf [1, 3, 0, 5] 0 [8, 4, 9, 6, 2, 7] 1)
 (.node 9 7 (.leaf [1, 3, 0, 5] 0 [8, 4, 9, 7] 1)
 (.node 9 8 (.leaf [1, 3, 0, 5] 0 [8, 4, 9] 0)
 (.exh 9))))))))
 (.node 6 8 (.leaf [1, 2, 7, 3] 1 [8, 4, 0, 5, 6] 0)
 (.node 6 9 (.leaf [1, 2, 7, 3] 1 [8, 4, 0, 5, 6, 9] 2)
 (.exh 6))))))))
 (.node 1 9 (.leaf [1, 9] 0 [8, 3, 0, 5, 2, 7] 1)
 (.exh 1))))))))
 (.node 3 5 (.leaf [1, 3, 5] 0 [8, 4, 0, 6, 2, 7] 1)
 (.node 3 6 (.leaf [1, 3, 6] 0 [8, 4, 0, 5, 2, 7] 1)
 (.node 3 7 (.leaf [1, 3, 7] 1 [8, 4, 0, 5, 2] 0)
 (.node 3 8 (.leaf [1, 2, 7, 4, 0, 5] 0 [8, 3] 0)
 (.node 3 9 (.leaf [1, 3, 9] 0 [8, 4, 0, 5, 2, 7] 1)
 (.exh 3))))))))

theorem T0_ok : chk N0 10 1 8 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28973_aux

open PEqualNP.Outside.L_lib_28973_aux in
theorem PEqualNP.Outside.L_lib_28973 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 10 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 10 1 8 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
