import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30866_aux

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

def N0 : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]

def G0 : List (ℕ × ℕ) := [(0, 11), (0, 12), (1, 2), (1, 13), (2, 3), (2, 4), (3, 4), (3, 14), (4, 5), (4, 15), (5, 6), (5, 16), (6, 7), (6, 17), (7, 8), (7, 9), (8, 9), (8, 18), (9, 10), (9, 19), (10, 0), (10, 1), (11, 1), (11, 2), (11, 12), (12, 1), (12, 2), (13, 2), (13, 3), (14, 4), (14, 5), (15, 5), (15, 6), (16, 6), (16, 7), (17, 7), (17, 8), (18, 9), (18, 10), (19, 0), (19, 10)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,2] 0 [11,1,13,3,14,5,16,7,9,19] 1
def a1 : Tr := Tr.leaf [4,5,6,7,8,9,19,2,3] 0 [11,1,13,0] 0
def a2 : Tr := Tr.leaf [4,5,6,7,8,9,19,3] 0 [11,1,13,0] 0
def a3 : Tr := Tr.leaf [4,5,6,7,8,9,19] 0 [11,1,13,0] 0
def a4 : Tr := Tr.leaf [4,5,6,7,8,9,19] 1 [11,1,13,0] 0
def a5 : Tr := Tr.leaf [4,5,6,7,8,9,19] 2 [11,1,13,0] 0
def a6 : Tr := Tr.leaf [4,5,6,7,8,9,19] 3 [11,1,13,0] 0
def a7 : Tr := Tr.leaf [4,5,6,7,8,9,19] 4 [11,1,13,0] 0
def a8 : Tr := Tr.leaf [4,5,6,7,8,9,19] 5 [11,1,13,0] 0
def a9 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,1,13] 7 [11,2,3,14,5,16,7,9,19] 0
def a10 : Tr := Tr.leaf [4,5,6,7,8,9,19,12,2,3] 0 [11,1,13,0] 0
def a11 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,2] 0 [11,1,13,3,14,5,16,7,9,19] 2
def a12 : Tr := Tr.leaf [4,5,6,7,8,9,19,14] 0 [11,1,13,0] 0
def a13 : Tr := Tr.leaf [4,5,6,7,8,9,19,15] 1 [11,1,13,0] 0
def a14 : Tr := Tr.leaf [4,5,6,7,8,9,19,16] 2 [11,1,13,0] 0
def a15 : Tr := Tr.leaf [4,5,6,7,8,9,19,17] 3 [11,1,13,0] 0
def a16 : Tr := Tr.leaf [4,5,6,7,8,9,19,18] 5 [11,1,13,0] 0
def a17 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2,3] 0 [11,1,13] 1
def a18 : Tr := Tr.leaf [4,15,6,17,8,18,10,1,13] 0 [11,2,3,14,5,16,7,9,19,0] 0
def a19 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13] 1 [11,2,3,14,0] 0
def a20 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14] 1
def a21 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,1,13] 1 [11,2,3,14] 1
def a22 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,1,13] 1 [11,2,3,14] 2
def a23 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2] 0 [11,1,13,3,14,6,17,8,18,10] 1
def a24 : Tr := Tr.leaf [4,5,6,17,8,18,10,1,13] 1 [11,2,3,14,7,9,19,0] 0
def a25 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2] 0 [11,1,13,3,14,8,18,10] 1
def a26 : Tr := Tr.leaf [4,5,6,7,8,18,10,1,13] 1 [11,2,3,14,9,19,0] 0
def a27 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,10] 1
def a28 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,1,13] 1 [11,2,3,14] 0
def a29 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13] 1 [11,2,3,14,12] 1
def a30 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14] 2
def a31 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2] 0 [11,1,13,3,14,15,6,17,8,18,10] 1
def a32 : Tr := Tr.leaf [4,5,6,17,8,18,10,1,13] 1 [11,2,3,14,16,7,9,19,0] 0
def a33 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2] 0 [11,1,13,3,14,17,8,18,10] 1
def a34 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,18,10] 1
def a35 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13] 1 [11,2,3,14,19,0] 0
def a36 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2,3] 0 [11,1,13,6,17,8,18,10] 1
def a37 : Tr := Tr.leaf [4,5,16,0,12,2,3] 0 [11,1,13,7,8,9,10] 1
def a38 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14,5,16] 1
def a39 : Tr := Tr.leaf [4,5,16,2,3] 0 [11,1,13,7,8,9,10,0] 0
def a40 : Tr := Tr.leaf [4,5,16,3] 0 [11,1,13,7,8,9,10,0] 0
def a41 : Tr := Tr.leaf [4,5,16] 0 [11,1,13,7,8,9,10,0] 0
def a42 : Tr := Tr.leaf [4,5,16] 1 [11,1,13,7,8,9,10,0] 0
def a43 : Tr := Tr.leaf [4,15,6,7,9,19,0,12,2] 0 [11,1,13,3,14,5,16,8,18,10] 1
def a44 : Tr := Tr.leaf [4,5,16,9,19,0,12,2,3] 0 [11,1,13,7,8,18,10] 1
def a45 : Tr := Tr.leaf [4,15,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,5,16,10] 1
def a46 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,1,13] 3 [11,2,3,14,5,16] 0
def a47 : Tr := Tr.leaf [4,5,16,12,2,3] 0 [11,1,13,7,8,9,10,0] 0
def a48 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14,5,16] 2
def a49 : Tr := Tr.leaf [4,5,16,14] 0 [11,1,13,7,8,9,10,0] 0
def a50 : Tr := Tr.leaf [4,5,16,15] 1 [11,1,13,7,8,9,10,0] 0
def a51 : Tr := Tr.leaf [4,15,6,7,9,19,0,12,2] 0 [11,1,13,3,14,5,16,17,8,18,10] 1
def a52 : Tr := Tr.leaf [4,15,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,5,16,18,10] 1
def a53 : Tr := Tr.leaf [4,5,16,19,0,12,2,3] 0 [11,1,13,7,8,9,10] 1
def a54 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2,3] 0 [11,1,13,8,18,10] 1
def a55 : Tr := Tr.leaf [4,5,6,7,0,12,2,3] 0 [11,1,13,9,10] 1
def a56 : Tr := Tr.leaf [4,15,6,17,8,9,10,0,12,2] 0 [11,1,13,3,14,5,16,7] 1
def a57 : Tr := Tr.leaf [4,5,6,7,2,3] 0 [11,1,13,9,10,0] 0
def a58 : Tr := Tr.leaf [4,5,6,7,3] 0 [11,1,13,9,10,0] 0
def a59 : Tr := Tr.leaf [4,5,6,7] 0 [11,1,13,9,10,0] 0
def a60 : Tr := Tr.leaf [4,5,6,7] 1 [11,1,13,9,10,0] 0
def a61 : Tr := Tr.leaf [4,5,6,7] 2 [11,1,13,9,10,0] 0
def a62 : Tr := Tr.leaf [4,15,6,17,8,9,19,0,12,2] 0 [11,1,13,3,14,5,16,7,10] 1
def a63 : Tr := Tr.leaf [4,15,6,17,8,9,10,0,12,1,13] 5 [11,2,3,14,5,16,7] 0
def a64 : Tr := Tr.leaf [4,5,6,7,12,2,3] 0 [11,1,13,9,10,0] 0
def a65 : Tr := Tr.leaf [4,15,6,17,8,9,10,0,12,2] 0 [11,1,13,3,14,5,16,7] 2
def a66 : Tr := Tr.leaf [4,5,6,7,14] 0 [11,1,13,9,10,0] 0
def a67 : Tr := Tr.leaf [4,5,6,7,15] 1 [11,1,13,9,10,0] 0
def a68 : Tr := Tr.leaf [4,5,6,7,16] 2 [11,1,13,9,10,0] 0
def a69 : Tr := Tr.leaf [4,5,6,7,17] 3 [11,1,13,9,10,0] 0
def a70 : Tr := Tr.leaf [4,15,6,17,8,9,19,0,12,2] 0 [11,1,13,3,14,5,16,7,18,10] 1
def a71 : Tr := Tr.leaf [4,5,6,7,19,0,12,2,3] 0 [11,1,13,9,10] 1
def a72 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2,3] 0 [11,1,13,10] 1
def a73 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2,3] 0 [11,1,13] 0
def a74 : Tr := Tr.leaf [4,15,6,17,8,18,10,1,13,12] 7 [11,2,3,14,5,16,7,9,19,0] 0
def a75 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13,14] 0 [11,2,3,0] 0
def a76 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2] 0 [11,1,13,3] 1
def a77 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,1,13,14] 0 [11,2,3] 1
def a78 : Tr := Tr.leaf [4,15,6,17,8,18,10,1,13,14] 0 [11,2,3,5,16,7,9,19,0] 0
def a79 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2] 0 [11,1,13,3,6,17,8,18,10] 1
def a80 : Tr := Tr.leaf [4,5,6,17,8,18,10,1,13,14] 0 [11,2,3,7,9,19,0] 0
def a81 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2] 0 [11,1,13,3,8,18,10] 1
def a82 : Tr := Tr.leaf [4,5,6,7,8,18,10,1,13,14] 0 [11,2,3,9,19,0] 0
def a83 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2] 0 [11,1,13,3,10] 1
def a84 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,1,13,14] 0 [11,2,3] 0
def a85 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13,14] 0 [11,2,3,12] 1
def a86 : Tr := Tr.leaf [4,5,6,7,8,9,10,0,12,2] 0 [11,1,13,3] 2
def a87 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2] 0 [11,1,13,3,15,6,17,8,18,10] 1
def a88 : Tr := Tr.leaf [4,5,6,17,8,18,10,1,13,14] 0 [11,2,3,16,7,9,19,0] 0
def a89 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2] 0 [11,1,13,3,17,8,18,10] 1
def a90 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2] 0 [11,1,13,3,18,10] 1
def a91 : Tr := Tr.leaf [4,5,6,7,8,9,10,1,13,14] 0 [11,2,3,19,0] 0
def a92 : Tr := Tr.leaf [4,5,16,7,9,19,0,12,2,3] 0 [11,1,13,15,6,17,8,18,10] 1
def a93 : Tr := Tr.leaf [4,5,0,12,2,3] 0 [11,1,13,16,6,7,8,9,10] 1
def a94 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14,5] 1
def a95 : Tr := Tr.leaf [4,5,2,3] 0 [11,1,13,16,6,7,8,9,10,0] 0
def a96 : Tr := Tr.leaf [4,5,3] 0 [11,1,13,16,6,7,8,9,10,0] 0
def a97 : Tr := Tr.leaf [4,5] 0 [11,1,13,16,6,7,8,9,10,0] 0
def a98 : Tr := Tr.leaf [4,5,7,9,19,0,12,2,3] 0 [11,1,13,16,6,17,8,18,10] 1
def a99 : Tr := Tr.leaf [4,15,6,7,9,19,0,12,2] 0 [11,1,13,3,14,5,8,18,10] 1
def a100 : Tr := Tr.leaf [4,5,9,19,0,12,2,3] 0 [11,1,13,16,6,7,8,18,10] 1
def a101 : Tr := Tr.leaf [4,15,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,5,10] 1
def a102 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,1,13,16] 2 [11,2,3,14,5] 0
def a103 : Tr := Tr.leaf [4,5,12,2,3] 0 [11,1,13,16,6,7,8,9,10,0] 0
def a104 : Tr := Tr.leaf [4,15,6,7,8,9,10,0,12,2] 0 [11,1,13,3,14,5] 2
def a105 : Tr := Tr.leaf [4,5,14] 0 [11,1,13,16,6,7,8,9,10,0] 0
def a106 : Tr := Tr.leaf [4,5,15] 1 [11,1,13,16,6,7,8,9,10,0] 0
def a107 : Tr := Tr.leaf [4,15,6,7,9,19,0,12,2] 0 [11,1,13,3,14,5,17,8,18,10] 1
def a108 : Tr := Tr.leaf [4,15,6,7,8,9,19,0,12,2] 0 [11,1,13,3,14,5,18,10] 1
def a109 : Tr := Tr.leaf [4,5,19,0,12,2,3] 0 [11,1,13,16,6,7,8,9,10] 1
def a110 : Tr := Tr.leaf [4,5,6,7,9,19,0,12,2,3] 0 [11,1,13,17,8,18,10] 1
def a111 : Tr := Tr.leaf [4,5,6,7,8,9,19,0,12,2,3] 0 [11,1,13,18,10] 1
def a112 : Tr := Tr.leaf [4,5,6,7,8,9,0,12,2,3] 0 [11,1,13,19,10] 1
def a113 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,2] 0 [11,1,13,3,14,5,16,7,9] 1
def a114 : Tr := Tr.leaf [4,5,6,7,8,9,2,3] 0 [11,1,13,19,0] 0
def a115 : Tr := Tr.leaf [4,5,6,7,8,9,3] 0 [11,1,13,19,0] 0
def a116 : Tr := Tr.leaf [4,5,6,7,8,9] 0 [11,1,13,19,0] 0
def a117 : Tr := Tr.leaf [4,5,6,7,8,9] 1 [11,1,13,19,0] 0
def a118 : Tr := Tr.leaf [4,5,6,7,8,9] 2 [11,1,13,19,0] 0
def a119 : Tr := Tr.leaf [4,5,6,7,8,9] 3 [11,1,13,19,0] 0
def a120 : Tr := Tr.leaf [4,5,6,7,8,9] 4 [11,1,13,19,0] 0
def a121 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,1,13,19] 7 [11,2,3,14,5,16,7,9] 0
def a122 : Tr := Tr.leaf [4,5,6,7,8,9,12,2,3] 0 [11,1,13,19,0] 0
def a123 : Tr := Tr.leaf [4,15,6,17,8,18,10,0,12,2] 0 [11,1,13,3,14,5,16,7,9] 2
def a124 : Tr := Tr.leaf [4,5,6,7,8,9,14] 0 [11,1,13,19,0] 0
def a125 : Tr := Tr.leaf [4,5,6,7,8,9,15] 1 [11,1,13,19,0] 0
def a126 : Tr := Tr.leaf [4,5,6,7,8,9,16] 2 [11,1,13,19,0] 0
def a127 : Tr := Tr.leaf [4,5,6,7,8,9,17] 3 [11,1,13,19,0] 0
def a128 : Tr := Tr.leaf [4,5,6,7,8,9,18] 5 [11,1,13,19,0] 0

def T1 : Tr :=
(B 13 0 (B 19 1 a0
(B 19 2 a1
(B 19 3 a2
(B 19 4 a3
(B 19 5 a4
(B 19 6 a5
(B 19 7 a6
(B 19 8 a7
(B 19 9 a8
(B 19 11 a9
(B 19 12 a10
(B 19 13 a11
(B 19 14 a12
(B 19 15 a13
(B 19 16 a14
(B 19 17 a15
(B 19 18 a16
(X 19))))))))))))))))))
(B 13 1 a17
(B 13 4 a18
(B 13 5 (B 14 0 a19
(B 14 1 a20
(B 14 2 a21
(B 14 3 a22
(B 14 6 a23
(B 14 7 a24
(B 14 8 a25
(B 14 9 a26
(B 14 10 a27
(B 14 11 a28
(B 14 12 a29
(B 14 13 a30
(B 14 15 a31
(B 14 16 a32
(B 14 17 a33
(B 14 18 a34
(B 14 19 a35
(X 14))))))))))))))))))
(B 13 6 a36
(B 13 7 (B 16 0 a37
(B 16 1 a38
(B 16 2 a39
(B 16 3 a40
(B 16 4 a41
(B 16 5 a42
(B 16 8 a43
(B 16 9 a44
(B 16 10 a45
(B 16 11 a46
(B 16 12 a47
(B 16 13 a48
(B 16 14 a49
(B 16 15 a50
(B 16 17 a51
(B 16 18 a52
(B 16 19 a53
(X 16))))))))))))))))))
(B 13 8 a54
(B 13 9 (B 7 0 a55
(B 7 1 a56
(B 7 2 a57
(B 7 3 a58
(B 7 4 a59
(B 7 5 a60
(B 7 6 a61
(B 7 10 a62
(B 7 11 a63
(B 7 12 a64
(B 7 13 a65
(B 7 14 a66
(B 7 15 a67
(B 7 16 a68
(B 7 17 a69
(B 7 18 a70
(B 7 19 a71
(X 7))))))))))))))))))
(B 13 10 a72
(B 13 11 a73
(B 13 12 a74
(B 13 14 (B 3 0 a75
(B 3 1 a76
(B 3 2 a77
(B 3 5 a78
(B 3 6 a79
(B 3 7 a80
(B 3 8 a81
(B 3 9 a82
(B 3 10 a83
(B 3 11 a84
(B 3 12 a85
(B 3 13 a86
(B 3 15 a87
(B 3 16 a88
(B 3 17 a89
(B 3 18 a90
(B 3 19 a91
(X 3))))))))))))))))))
(B 13 15 a92
(B 13 16 (B 5 0 a93
(B 5 1 a94
(B 5 2 a95
(B 5 3 a96
(B 5 4 a97
(B 5 7 a98
(B 5 8 a99
(B 5 9 a100
(B 5 10 a101
(B 5 11 a102
(B 5 12 a103
(B 5 13 a104
(B 5 14 a105
(B 5 15 a106
(B 5 17 a107
(B 5 18 a108
(B 5 19 a109
(X 5))))))))))))))))))
(B 13 17 a110
(B 13 18 a111
(B 13 19 (B 9 0 a112
(B 9 1 a113
(B 9 2 a114
(B 9 3 a115
(B 9 4 a116
(B 9 5 a117
(B 9 6 a118
(B 9 7 a119
(B 9 8 a120
(B 9 11 a121
(B 9 12 a122
(B 9 13 a123
(B 9 14 a124
(B 9 15 a125
(B 9 16 a126
(B 9 17 a127
(B 9 18 a128
(X 9))))))))))))))))))
(X 13))))))))))))))))))

def T0 : Tr :=
T1

theorem T0_ok : chk N0 20 4 11 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30866_aux

open PEqualNP.Outside.L_lib_30866_aux in
theorem PEqualNP.Outside.L_lib_30866 : (
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 20 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 20 4 11 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
