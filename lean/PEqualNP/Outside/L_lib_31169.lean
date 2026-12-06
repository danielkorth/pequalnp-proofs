import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31169_aux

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

def N0 : List (List ℕ) := [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [3, 21], [1, 22], [20, 23], [3, 24], [21, 25], [5, 26], [21, 27], [7, 28], [21, 29], [9, 30], [21, 31], [11, 32], [21, 33], [13, 34], [21, 35], [15, 36], [21, 37], [17, 38], [21, 39], [19, 20]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 20), (1, 2), (1, 39), (2, 3), (2, 22), (3, 1), (3, 4), (4, 5), (4, 24), (5, 1), (5, 6), (6, 7), (6, 26), (7, 1), (7, 8), (8, 9), (8, 28), (9, 1), (9, 10), (10, 11), (10, 30), (11, 1), (11, 12), (12, 13), (12, 32), (13, 1), (13, 14), (14, 15), (14, 34), (15, 1), (15, 16), (16, 17), (16, 36), (17, 1), (17, 18), (18, 19), (18, 38), (19, 0), (19, 1), (20, 3), (20, 21), (21, 1), (21, 22), (22, 20), (22, 23), (23, 3), (23, 24), (24, 21), (24, 25), (25, 5), (25, 26), (26, 21), (26, 27), (27, 7), (27, 28), (28, 21), (28, 29), (29, 9), (29, 30), (30, 21), (30, 31), (31, 11), (31, 32), (32, 21), (32, 33), (33, 13), (33, 34), (34, 21), (34, 35), (35, 15), (35, 36), (36, 21), (36, 37), (37, 17), (37, 38), (38, 21), (38, 39), (39, 19), (39, 20)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,0] 1
def a1 : Tr := Tr.leaf [21,0,20] 0 [22,23,3,1,2] 2
def a2 : Tr := Tr.leaf [21,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,38] 0 [22,20,1,39,19,0] 2
def a3 : Tr := Tr.leaf [21,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,38] 0 [22,20,1,2] 0
def a4 : Tr := Tr.leaf [21,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a5 : Tr := Tr.leaf [21,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a6 : Tr := Tr.leaf [21,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a7 : Tr := Tr.leaf [21,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a8 : Tr := Tr.leaf [21,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a9 : Tr := Tr.leaf [21,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a10 : Tr := Tr.leaf [21,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a11 : Tr := Tr.leaf [21,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a12 : Tr := Tr.leaf [21,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a13 : Tr := Tr.leaf [21,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a14 : Tr := Tr.leaf [21,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a15 : Tr := Tr.leaf [21,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a16 : Tr := Tr.leaf [21,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a17 : Tr := Tr.leaf [21,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a18 : Tr := Tr.leaf [21,18,19,0,20] 0 [22,23,3,1,2] 2
def a19 : Tr := Tr.leaf [21,19,0,20] 0 [22,23,3,1,2] 2
def a20 : Tr := Tr.leaf [21,20] 0 [22,23,3,1,2] 2
def a21 : Tr := Tr.leaf [21,23,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,38] 0 [22,20,1,2] 0
def a22 : Tr := Tr.leaf [21,24] 0 [22,20,1,2,3] 2
def a23 : Tr := Tr.leaf [21,25,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a24 : Tr := Tr.leaf [21,26] 0 [22,20,1,2,3] 2
def a25 : Tr := Tr.leaf [21,27,7,8,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a26 : Tr := Tr.leaf [21,28] 0 [22,20,1,2,3] 2
def a27 : Tr := Tr.leaf [21,29,9,10,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a28 : Tr := Tr.leaf [21,30] 0 [22,20,1,2,3] 2
def a29 : Tr := Tr.leaf [21,31,11,12,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a30 : Tr := Tr.leaf [21,32] 0 [22,20,1,2,3] 2
def a31 : Tr := Tr.leaf [21,33,13,14,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a32 : Tr := Tr.leaf [21,34] 0 [22,20,1,2,3] 2
def a33 : Tr := Tr.leaf [21,35,15,16,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a34 : Tr := Tr.leaf [21,36] 0 [22,20,1,2,3] 2
def a35 : Tr := Tr.leaf [21,37,17,18,19,0,20] 0 [22,23,3,1,2] 2
def a36 : Tr := Tr.leaf [21,38] 0 [22,20,1,2,3] 2
def a37 : Tr := Tr.leaf [21,39,19,0,20] 0 [22,23,3,1,2] 2
def a38 : Tr := Tr.leaf [21,1,39,19,0] 1 [22,20,2] 0
def a39 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a40 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a41 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a42 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a43 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a44 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a45 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,10,11,12,13,14,15,16,17,18,19,0] 1
def a46 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,11,12,13,14,15,16,17,18,19,0] 1
def a47 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,12,13,14,15,16,17,18,19,0] 1
def a48 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,13,14,15,16,17,18,19,0] 1
def a49 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,14,15,16,17,18,19,0] 1
def a50 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,15,16,17,18,19,0] 1
def a51 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,16,17,18,19,0] 1
def a52 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,17,18,19,0] 1
def a53 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,18,19,0] 1
def a54 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,19,0] 1
def a55 : Tr := Tr.leaf [21,1,2,3] 1 [22,20] 0
def a56 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,23,24,25,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a57 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,24,25,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a58 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,25,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a59 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,26,27,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a60 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,27,7,8,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a61 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,28,29,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a62 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,29,9,10,11,12,13,14,15,16,17,18,19,0] 1
def a63 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,30,31,11,12,13,14,15,16,17,18,19,0] 1
def a64 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,31,11,12,13,14,15,16,17,18,19,0] 1
def a65 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,32,33,13,14,15,16,17,18,19,0] 1
def a66 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,33,13,14,15,16,17,18,19,0] 1
def a67 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,34,35,15,16,17,18,19,0] 1
def a68 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,35,15,16,17,18,19,0] 1
def a69 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,36,37,17,18,19,0] 1
def a70 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,37,17,18,19,0] 1
def a71 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,38,39,19,0] 1
def a72 : Tr := Tr.leaf [21,1,2,3] 1 [22,20,39,19,0] 1

def T0 : Tr :=
(B 20 0 a0
(B 20 1 (B 21 0 a1
(B 21 2 a2
(B 21 3 a3
(B 21 4 a4
(B 21 5 a5
(B 21 6 a6
(B 21 7 a7
(B 21 8 a8
(B 21 9 a9
(B 21 10 a10
(B 21 11 a11
(B 21 12 a12
(B 21 13 a13
(B 21 14 a14
(B 21 15 a15
(B 21 16 a16
(B 21 17 a17
(B 21 18 a18
(B 21 19 a19
(B 21 20 a20
(B 21 23 a21
(B 21 24 a22
(B 21 25 a23
(B 21 26 a24
(B 21 27 a25
(B 21 28 a26
(B 21 29 a27
(B 21 30 a28
(B 21 31 a29
(B 21 32 a30
(B 21 33 a31
(B 21 34 a32
(B 21 35 a33
(B 21 36 a34
(B 21 37 a35
(B 21 38 a36
(B 21 39 a37
(X 21))))))))))))))))))))))))))))))))))))))
(B 20 2 a38
(B 20 4 a39
(B 20 5 a40
(B 20 6 a41
(B 20 7 a42
(B 20 8 a43
(B 20 9 a44
(B 20 10 a45
(B 20 11 a46
(B 20 12 a47
(B 20 13 a48
(B 20 14 a49
(B 20 15 a50
(B 20 16 a51
(B 20 17 a52
(B 20 18 a53
(B 20 19 a54
(B 20 22 a55
(B 20 23 a56
(B 20 24 a57
(B 20 25 a58
(B 20 26 a59
(B 20 27 a60
(B 20 28 a61
(B 20 29 a62
(B 20 30 a63
(B 20 31 a64
(B 20 32 a65
(B 20 33 a66
(B 20 34 a67
(B 20 35 a68
(B 20 36 a69
(B 20 37 a70
(B 20 38 a71
(B 20 39 a72
(X 20))))))))))))))))))))))))))))))))))))))

theorem T0_ok : chk N0 40 21 22 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_31169_aux

open PEqualNP.Outside.L_lib_31169_aux in
theorem PEqualNP.Outside.L_lib_31169 : (
  let N : List (List ℕ) := [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [3, 21], [1, 22], [20, 23], [3, 24], [21, 25], [5, 26], [21, 27], [7, 28], [21, 29], [9, 30], [21, 31], [11, 32], [21, 33], [13, 34], [21, 35], [15, 36], [21, 37], [17, 38], [21, 39], [19, 20]]
  ∀ M : List (List ℕ), M.length = 40 →
    (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 22 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 40 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 40 21 22 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
