import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30038_aux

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

def N0 : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 13], [0, 15], [3, 4], [6, 12], [0, 6]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 7), (1, 2), (1, 10), (2, 3), (2, 11), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6), (5, 14), (6, 0), (6, 1), (7, 1), (7, 8), (8, 2), (8, 9), (9, 1), (9, 2), (10, 2), (10, 3), (11, 3), (11, 13), (12, 0), (12, 15), (13, 3), (13, 4), (14, 6), (14, 12), (15, 0), (15, 6)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [2,11,13,4,6] 0 [12,0,1,10,3,5,14] 0
def a1 : Tr := Tr.leaf [2,11,13,4,0,1] 0 [12,15,6,3,5] 2
def a2 : Tr := Tr.leaf [2,11,13,4,1] 0 [12,15,6,3,5] 2
def a3 : Tr := Tr.leaf [2,11,13,4] 0 [12,0,1,10,3,5,6] 1
def a4 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9] 1
def a5 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,9,3,5,14] 0
def a6 : Tr := Tr.leaf [2,11,13,0,1] 0 [12,15,6,3,4] 3
def a7 : Tr := Tr.leaf [2,11,13,1] 0 [12,0,7,8,9,4,3] 5
def a8 : Tr := Tr.leaf [2,11,13] 0 [12,0,1,10,3,4] 4
def a9 : Tr := Tr.leaf [2,11,13,5,6,1] 0 [12,0,7,8,9,4,3] 5
def a10 : Tr := Tr.leaf [2,11,13,6,1] 0 [12,0,7,8,9,4,3] 5
def a11 : Tr := Tr.leaf [2,11,13,7,1] 0 [12,15,6,3,4] 3
def a12 : Tr := Tr.leaf [2,11,13,8] 0 [12,0,1,10,3,4] 4
def a13 : Tr := Tr.leaf [2,11,13,9,1] 0 [12,15,6,3,4] 3
def a14 : Tr := Tr.leaf [2,11,13,10] 0 [12,0,7,8,9,4,3] 5
def a15 : Tr := Tr.leaf [2,11,13] 1 [12,0,1,10,3,4] 4
def a16 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8] 1
def a17 : Tr := Tr.leaf [2,11,0,1] 0 [12,15,6,3,4] 3
def a18 : Tr := Tr.leaf [2,11,1] 0 [12,0,7,8,9,4,3] 5
def a19 : Tr := Tr.leaf [2,11] 0 [12,0,1,10,3,4] 4
def a20 : Tr := Tr.leaf [2,3,4] 1 [12,0,1] 1
def a21 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10] 1
def a22 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10] 2
def a23 : Tr := Tr.leaf [2,3,0,7,8] 0 [12,15,6,1,10,4,5] 2
def a24 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,4,5,6] 1
def a25 : Tr := Tr.leaf [2,3] 0 [12,0,1,10,4,5,6] 1
def a26 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,4,5,14] 0
def a27 : Tr := Tr.leaf [2,3,7,8] 0 [12,0,1,10,4,5,6] 1
def a28 : Tr := Tr.leaf [2,3,8] 0 [12,0,1,10,4,5,6] 1
def a29 : Tr := Tr.leaf [2,3,9] 0 [12,0,1,10,4,5,6] 1
def a30 : Tr := Tr.leaf [2,3,10] 0 [12,0,7,8,9,4,5,6] 1
def a31 : Tr := Tr.leaf [2,3,11] 1 [12,0,1,10,4,5,6] 1
def a32 : Tr := Tr.leaf [2,3,5,14,0,7,8] 0 [12,15,6,1,10,4] 2
def a33 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,9,4,6] 1
def a34 : Tr := Tr.leaf [2,3,5,14] 0 [12,0,1,10,4,6] 1
def a35 : Tr := Tr.leaf [2,3,5,14] 1 [12,0,1,10,4,6] 1
def a36 : Tr := Tr.leaf [2,11,4,5,14] 2 [12,0,1,3] 0
def a37 : Tr := Tr.leaf [2,3,5,14] 2 [12,0,1,10,4,6] 1
def a38 : Tr := Tr.leaf [2,3,5,14,7,8] 0 [12,0,1,10,4,6] 1
def a39 : Tr := Tr.leaf [2,3,5,14,8] 0 [12,0,1,10,4,6] 1
def a40 : Tr := Tr.leaf [2,3,5,14,9] 0 [12,0,1,10,4,6] 1
def a41 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,7,8,9,4,6] 1
def a42 : Tr := Tr.leaf [2,3,5,14,11] 1 [12,0,1,10,4,6] 1
def a43 : Tr := Tr.leaf [2,3,5,14,13] 1 [12,0,1,10,4,6] 1
def a44 : Tr := Tr.leaf [2,3,5,14,15,1] 0 [12,0,7,8,9,4,6] 1
def a45 : Tr := Tr.leaf [2,3,5,14,15] 0 [12,0,1,10,4,6] 1
def a46 : Tr := Tr.leaf [2,3,5,14,15] 1 [12,0,1,10,4,6] 1
def a47 : Tr := Tr.leaf [2,11,4,5,14,15] 2 [12,0,1,3] 0
def a48 : Tr := Tr.leaf [2,3,4] 1 [12,15,5,14] 0
def a49 : Tr := Tr.leaf [2,3,5,14,15,7,8] 0 [12,0,1,10,4,6] 1
def a50 : Tr := Tr.leaf [2,3,5,14,15,8] 0 [12,0,1,10,4,6] 1
def a51 : Tr := Tr.leaf [2,3,5,14,15,9] 0 [12,0,1,10,4,6] 1
def a52 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,7,8,9,4,6] 1
def a53 : Tr := Tr.leaf [2,3,4] 1 [12,15,11,13] 0
def a54 : Tr := Tr.leaf [2,3,4] 1 [12,15] 0
def a55 : Tr := Tr.leaf [2,3,4] 1 [12,15,13] 0
def a56 : Tr := Tr.leaf [2,3,4] 1 [12,15,14] 0
def a57 : Tr := Tr.leaf [2,3,13] 1 [12,0,1,10,4,5,6] 1
def a58 : Tr := Tr.leaf [2,3,5,0,7,8] 0 [12,15,6,1,10,4] 2
def a59 : Tr := Tr.leaf [2,3,5,1] 0 [12,0,7,8,9,4,6] 1
def a60 : Tr := Tr.leaf [2,3,5] 0 [12,0,1,10,4,6] 1
def a61 : Tr := Tr.leaf [2,3,5] 1 [12,0,1,10,4,6] 1
def a62 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,4,5] 5
def a63 : Tr := Tr.leaf [2,3,5,7,8] 0 [12,0,1,10,4,6] 1
def a64 : Tr := Tr.leaf [2,3,5,8] 0 [12,0,1,10,4,6] 1
def a65 : Tr := Tr.leaf [2,3,5,9] 0 [12,0,1,10,4,6] 1
def a66 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,7,8,9,4,6] 1
def a67 : Tr := Tr.leaf [2,3,5,11] 1 [12,0,1,10,4,6] 1
def a68 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,4,5] 0
def a69 : Tr := Tr.leaf [2,3,5,13] 1 [12,0,1,10,4,6] 1
def a70 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,4,5,15] 1
def a71 : Tr := Tr.leaf [2,3,15,6,1] 0 [12,0,7,8,9,4,5,14] 0
def a72 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,5,6] 1
def a73 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,6] 1
def a74 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,7] 2
def a75 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,8] 2
def a76 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,9] 2
def a77 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,11,13] 0
def a78 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10] 0
def a79 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,13] 0
def a80 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,14,6] 1
def a81 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,15] 1
def a82 : Tr := Tr.leaf [2,3,0,7,8] 0 [12,15,6,1,4,5] 2
def a83 : Tr := Tr.leaf [2,3] 0 [12,0,1,4,5,6] 1
def a84 : Tr := Tr.leaf [2,3,7,8] 0 [12,0,1,4,5,6] 1
def a85 : Tr := Tr.leaf [2,3,8] 0 [12,0,1,4,5,6] 1
def a86 : Tr := Tr.leaf [2,3,9] 0 [12,0,1,4,5,6] 1
def a87 : Tr := Tr.leaf [2,3,10] 0 [12,0,1,4,5,6] 1
def a88 : Tr := Tr.leaf [2,3,11] 1 [12,0,1,4,5,6] 1
def a89 : Tr := Tr.leaf [2,3,5,14,0,7,8] 0 [12,15,6,1,4] 2
def a90 : Tr := Tr.leaf [2,3,5,14] 0 [12,0,1,4,6] 1
def a91 : Tr := Tr.leaf [2,3,5,14] 1 [12,0,1,4,6] 1
def a92 : Tr := Tr.leaf [2,11,4,5,14] 2 [12,0,1,10,3] 0
def a93 : Tr := Tr.leaf [2,3,5,14] 2 [12,0,1,4,6] 1
def a94 : Tr := Tr.leaf [2,3,5,14,7,8] 0 [12,0,1,4,6] 1
def a95 : Tr := Tr.leaf [2,3,5,14,8] 0 [12,0,1,4,6] 1
def a96 : Tr := Tr.leaf [2,3,5,14,9] 0 [12,0,1,4,6] 1
def a97 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,1,4,6] 1
def a98 : Tr := Tr.leaf [2,3,5,14,11] 1 [12,0,1,4,6] 1
def a99 : Tr := Tr.leaf [2,3,5,14,13] 1 [12,0,1,4,6] 1
def a100 : Tr := Tr.leaf [2,3,5,14,15] 0 [12,0,1,4,6] 1
def a101 : Tr := Tr.leaf [2,3,5,14,15] 1 [12,0,1,4,6] 1
def a102 : Tr := Tr.leaf [2,11,4,5,14,15] 2 [12,0,1,10,3] 0
def a103 : Tr := Tr.leaf [2,3,5,14,15,7,8] 0 [12,0,1,4,6] 1
def a104 : Tr := Tr.leaf [2,3,5,14,15,8] 0 [12,0,1,4,6] 1
def a105 : Tr := Tr.leaf [2,3,5,14,15,9] 0 [12,0,1,4,6] 1
def a106 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,1,4,6] 1
def a107 : Tr := Tr.leaf [2,3,13] 1 [12,0,1,4,5,6] 1
def a108 : Tr := Tr.leaf [2,3,5,0,7,8] 0 [12,15,6,1,4] 2
def a109 : Tr := Tr.leaf [2,3,5] 0 [12,0,1,4,6] 1
def a110 : Tr := Tr.leaf [2,3,5] 1 [12,0,1,4,6] 1
def a111 : Tr := Tr.leaf [2,3,5,7,8] 0 [12,0,1,4,6] 1
def a112 : Tr := Tr.leaf [2,3,5,8] 0 [12,0,1,4,6] 1
def a113 : Tr := Tr.leaf [2,3,5,9] 0 [12,0,1,4,6] 1
def a114 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,1,4,6] 1
def a115 : Tr := Tr.leaf [2,3,5,11] 1 [12,0,1,4,6] 1
def a116 : Tr := Tr.leaf [2,3,5,13] 1 [12,0,1,4,6] 1
def a117 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,5,6] 1
def a118 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,6] 1
def a119 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,7] 2
def a120 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,8] 2
def a121 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,9] 2
def a122 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13] 0
def a123 : Tr := Tr.leaf [2,3,4] 1 [12,0,1] 0
def a124 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13] 0
def a125 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,14,6] 1
def a126 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,15] 1
def a127 : Tr := Tr.leaf [2,11,5,6,1] 0 [12,0,7,8,9,4,3] 5
def a128 : Tr := Tr.leaf [2,11,6,1] 0 [12,0,7,8,9,4,3] 5
def a129 : Tr := Tr.leaf [2,11,7,1] 0 [12,15,6,3,4] 3
def a130 : Tr := Tr.leaf [2,11,8,1] 0 [12,15,6,3,4] 3
def a131 : Tr := Tr.leaf [2,11,9,1] 0 [12,15,6,3,4] 3
def a132 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,9,4,3] 5
def a133 : Tr := Tr.leaf [2,11,13,4,5,14] 3 [12,0,1,3] 0
def a134 : Tr := Tr.leaf [2,11,13,4,5,14,15] 3 [12,0,1,3] 0
def a135 : Tr := Tr.leaf [2,3,4] 1 [12,15,11] 0
def a136 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,11] 0
def a137 : Tr := Tr.leaf [2,11,13,4,5,14] 3 [12,0,1,10,3] 0
def a138 : Tr := Tr.leaf [2,11,13,4,5,14,15] 3 [12,0,1,10,3] 0
def a139 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11] 0
def a140 : Tr := Tr.leaf [2,11,14,6,1] 0 [12,0,7,8,9,4,3] 5
def a141 : Tr := Tr.leaf [2,11,15,6,1] 0 [12,0,7,8,9,4,3] 5
def a142 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,3,5,14] 0
def a143 : Tr := Tr.leaf [2,11,1] 0 [12,0,7,8,4,3] 4
def a144 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,4,5,6] 1
def a145 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,4,5,14] 0
def a146 : Tr := Tr.leaf [2,3,9,1] 0 [12,0,7,8,4,5,6] 1
def a147 : Tr := Tr.leaf [2,3,10] 0 [12,0,7,8,4,5,6] 1
def a148 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,4,6] 1
def a149 : Tr := Tr.leaf [2,3,5,14,9,1] 0 [12,0,7,8,4,6] 1
def a150 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,7,8,4,6] 1
def a151 : Tr := Tr.leaf [2,3,5,14,15,1] 0 [12,0,7,8,4,6] 1
def a152 : Tr := Tr.leaf [2,3,5,14,15,9,1] 0 [12,0,7,8,4,6] 1
def a153 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,7,8,4,6] 1
def a154 : Tr := Tr.leaf [2,3,5,1] 0 [12,0,7,8,4,6] 1
def a155 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,4,5] 4
def a156 : Tr := Tr.leaf [2,3,5,9,1] 0 [12,0,7,8,4,6] 1
def a157 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,7,8,4,6] 1
def a158 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,4,5] 0
def a159 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,4,5,15] 1
def a160 : Tr := Tr.leaf [2,3,15,6,1] 0 [12,0,7,8,4,5,14] 0
def a161 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,8,9] 2
def a162 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,8,9] 2
def a163 : Tr := Tr.leaf [2,11,5,6,1] 0 [12,0,7,8,4,3] 4
def a164 : Tr := Tr.leaf [2,11,6,1] 0 [12,0,7,8,4,3] 4
def a165 : Tr := Tr.leaf [2,11,8] 0 [12,0,1,10,3,4] 4
def a166 : Tr := Tr.leaf [2,11,9,1] 0 [12,0,7,8,4,3] 4
def a167 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,4,3] 4
def a168 : Tr := Tr.leaf [2,11,14,6,1] 0 [12,0,7,8,4,3] 4
def a169 : Tr := Tr.leaf [2,11,15,6,1] 0 [12,0,7,8,4,3] 4
def a170 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,5,6] 1
def a171 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,6] 1
def a172 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8] 2
def a173 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,10,3,5,14] 0
def a174 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,11,13] 0
def a175 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8] 0
def a176 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,13] 0
def a177 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,14,6] 1
def a178 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,15] 1
def a179 : Tr := Tr.leaf [2,11,13,14,6,1] 0 [12,0,7,8,9,4,3] 5
def a180 : Tr := Tr.leaf [2,11,13,15,6,1] 0 [12,0,7,8,9,4,3] 5
def a181 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,5,6] 1
def a182 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,6] 1
def a183 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9] 2
def a184 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9] 3
def a185 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,9,10,3,5,14] 0
def a186 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 1
def a187 : Tr := Tr.leaf [2,11,13,1] 0 [12,15,6,3,4] 3
def a188 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13,5,6] 1
def a189 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13,6] 1
def a190 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 2
def a191 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 3
def a192 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 4
def a193 : Tr := Tr.leaf [2,11,13,10] 0 [12,15,6,3,4] 3
def a194 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 5
def a195 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13] 0
def a196 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13,14,6] 1
def a197 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,11,13,15] 1
def a198 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9] 0
def a199 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13] 1
def a200 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13,5,6] 1
def a201 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13,6] 1
def a202 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13] 2
def a203 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13] 3
def a204 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13] 4
def a205 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13,11] 5
def a206 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13] 0
def a207 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13,14,6] 1
def a208 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,13,15] 1
def a209 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,14,6] 1
def a210 : Tr := Tr.leaf [2,3,4] 1 [12,0,7,8,9,15] 1
def a211 : Tr := Tr.leaf [2,11,13,4,7,1] 0 [12,15,6,3,5] 2
def a212 : Tr := Tr.leaf [2,11,13,4,8] 0 [12,0,1,10,3,5,6] 1
def a213 : Tr := Tr.leaf [2,11,13,4,9,1] 0 [12,15,6,3,5] 2
def a214 : Tr := Tr.leaf [2,11,13,4,10] 0 [12,15,6,3,5] 2
def a215 : Tr := Tr.leaf [2,11,13,4] 1 [12,0,1,10,3,5,6] 1
def a216 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10] 1
def a217 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10] 2
def a218 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,4] 0
def a219 : Tr := Tr.leaf [2,3,4,6] 1 [12,0,1,10,5,14] 0
def a220 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9] 1
def a221 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,4] 0
def a222 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,5,14] 0
def a223 : Tr := Tr.leaf [2,3,4,5,14,0,7,8] 0 [12,15,6,1,10] 2
def a224 : Tr := Tr.leaf [2,3,4,5,14,1] 0 [12,0,7,8,9,6] 1
def a225 : Tr := Tr.leaf [2,3,4,5,14] 0 [12,0,1,10,6] 1
def a226 : Tr := Tr.leaf [2,3,4,5,14] 1 [12,0,1,10,6] 1
def a227 : Tr := Tr.leaf [2,3,4,5,14] 2 [12,0,1,10,6] 1
def a228 : Tr := Tr.leaf [2,3,4,5,14] 3 [12,0,1,10,6] 1
def a229 : Tr := Tr.leaf [2,3,4,5,14,7,8] 0 [12,0,1,10,6] 1
def a230 : Tr := Tr.leaf [2,3,4,5,14,8] 0 [12,0,1,10,6] 1
def a231 : Tr := Tr.leaf [2,3,4,5,14,9] 0 [12,0,1,10,6] 1
def a232 : Tr := Tr.leaf [2,3,4,5,14,10] 0 [12,0,7,8,9,6] 1
def a233 : Tr := Tr.leaf [2,3,4,5,14,11] 1 [12,0,1,10,6] 1
def a234 : Tr := Tr.leaf [2,3,4,5,14,13] 1 [12,0,1,10,6] 1
def a235 : Tr := Tr.leaf [2,3,4,5,14,15,1] 0 [12,0,7,8,9,6] 1
def a236 : Tr := Tr.leaf [2,3,4,5,14,15] 0 [12,0,1,10,6] 1
def a237 : Tr := Tr.leaf [2,3,4,5,14,15] 1 [12,0,1,10,6] 1
def a238 : Tr := Tr.leaf [2,3,4,5,14,15] 2 [12,0,1,10,6] 1
def a239 : Tr := Tr.leaf [2,3,4,5,14,15] 3 [12,0,1,10,6] 1
def a240 : Tr := Tr.leaf [2,3,4,5,14,15,7,8] 0 [12,0,1,10,6] 1
def a241 : Tr := Tr.leaf [2,3,4,5,14,15,8] 0 [12,0,1,10,6] 1
def a242 : Tr := Tr.leaf [2,3,4,5,14,15,9] 0 [12,0,1,10,6] 1
def a243 : Tr := Tr.leaf [2,3,4,5,14,15,10] 0 [12,0,7,8,9,6] 1
def a244 : Tr := Tr.leaf [2,3,4,5,14,15,11] 1 [12,0,1,10,6] 1
def a245 : Tr := Tr.leaf [2,3,4,5,6,0,1] 0 [12,15] 0
def a246 : Tr := Tr.leaf [2,3,4,5,14,15,13] 1 [12,0,1,10,6] 1
def a247 : Tr := Tr.leaf [2,3,4,5,6,0,1] 0 [12,15,14] 0
def a248 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9] 2
def a249 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9] 3
def a250 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,11,13,4] 0
def a251 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9] 0
def a252 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,13,4] 0
def a253 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,14] 0
def a254 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,15] 1
def a255 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10,7] 2
def a256 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10,8,9] 2
def a257 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10,9] 2
def a258 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,11,13,4] 0
def a259 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10] 0
def a260 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,13,4] 0
def a261 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10,14] 0
def a262 : Tr := Tr.leaf [2,3,4,5,6] 1 [12,0,1,10,15] 1
def a263 : Tr := Tr.leaf [2,11,13,4] 2 [12,0,1,10,3,5,6] 1
def a264 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,4,14] 0
def a265 : Tr := Tr.leaf [2,11,13,4,14,1] 0 [12,15,6,3,5] 2
def a266 : Tr := Tr.leaf [2,11,13,4,14,10] 0 [12,15,6,3,5] 2
def a267 : Tr := Tr.leaf [2,11,13,4,6,0,7,8] 0 [12,15,1,10,3,5,14] 0
def a268 : Tr := Tr.leaf [2,11,13,4,6,0,1] 0 [12,15,10,3,5,14] 0
def a269 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,11,13,4,14] 0
def a270 : Tr := Tr.leaf [2,3,5,6] 1 [12,0,1,10,13,4,14] 0
def a271 : Tr := Tr.leaf [2,11,13,4,15] 0 [12,0,1,10,3,5,6] 1
def a272 : Tr := Tr.leaf [2,11,13,4,6,0,1] 0 [12,15,3,5,14] 0
def a273 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,4] 1
def a274 : Tr := Tr.leaf [2,3,4,6,0,1] 0 [12,15,5,14] 0
def a275 : Tr := Tr.leaf [2,11,13,4,15,7,8] 0 [12,0,1,10,3,5,6] 1
def a276 : Tr := Tr.leaf [2,11,13,4,15,8] 0 [12,0,1,10,3,5,6] 1
def a277 : Tr := Tr.leaf [2,11,13,4,6,0,7,8] 0 [12,15,9,1,10,3,5,14] 0
def a278 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,11,13,4] 1
def a279 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,13,4] 1
def a280 : Tr := Tr.leaf [2,11,13,4,6] 3 [12,0,1,10,3,5,14] 0
def a281 : Tr := Tr.leaf [2,3,0,1] 0 [12,15,6,5] 2
def a282 : Tr := Tr.leaf [2,3,1] 0 [12,15,6,5] 2
def a283 : Tr := Tr.leaf [2,3] 0 [12,15,6,5] 2
def a284 : Tr := Tr.leaf [2,11,13,4,5,14,0,7,8] 0 [12,15,6,1,10,3] 2
def a285 : Tr := Tr.leaf [2,3,4,5,14] 0 [12,0,7,8,9,6] 1
def a286 : Tr := Tr.leaf [2,3,4,5,14] 1 [12,0,7,8,9,6] 1
def a287 : Tr := Tr.leaf [2,3,4,5,14] 2 [12,0,7,8,9,6] 1
def a288 : Tr := Tr.leaf [2,3,4,5,14] 3 [12,0,7,8,9,6] 1
def a289 : Tr := Tr.leaf [2,11,13,4,5,14,7,8] 0 [12,0,1,10,3,6] 1
def a290 : Tr := Tr.leaf [2,11,13,4,5,14,8] 0 [12,0,1,10,3,6] 1
def a291 : Tr := Tr.leaf [2,11,13,4,5,14,9] 0 [12,0,1,10,3,6] 1
def a292 : Tr := Tr.leaf [2,3,4,5,14,11] 1 [12,0,7,8,9,6] 1
def a293 : Tr := Tr.leaf [2,3,4,5,14,13] 1 [12,0,7,8,9,6] 1
def a294 : Tr := Tr.leaf [2,3,4,5,14,15] 0 [12,0,7,8,9,6] 1
def a295 : Tr := Tr.leaf [2,3,4,5,14,15] 1 [12,0,7,8,9,6] 1
def a296 : Tr := Tr.leaf [2,3,4,5,14,15] 2 [12,0,7,8,9,6] 1
def a297 : Tr := Tr.leaf [2,3,4,5,14,15] 3 [12,0,7,8,9,6] 1
def a298 : Tr := Tr.leaf [2,11,13,4,5,14,15,7,8] 0 [12,0,1,10,3,6] 1
def a299 : Tr := Tr.leaf [2,11,13,4,5,14,15,8] 0 [12,0,1,10,3,6] 1
def a300 : Tr := Tr.leaf [2,11,13,4,5,14,15,9] 0 [12,0,1,10,3,6] 1
def a301 : Tr := Tr.leaf [2,3,4,5,14,15,11] 1 [12,0,7,8,9,6] 1
def a302 : Tr := Tr.leaf [2,3,4,5,14,15,13] 1 [12,0,7,8,9,6] 1
def a303 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,11,13,4,5,14] 0
def a304 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,13,4,5,14] 0
def a305 : Tr := Tr.leaf [2,3,7,1] 0 [12,15,6,5] 2
def a306 : Tr := Tr.leaf [2,3,8] 0 [12,15,6,5] 2
def a307 : Tr := Tr.leaf [2,3,9,1] 0 [12,15,6,5] 2
def a308 : Tr := Tr.leaf [2,3,10] 0 [12,15,6,5] 2
def a309 : Tr := Tr.leaf [2,3,11] 1 [12,15,6,5] 2
def a310 : Tr := Tr.leaf [2,11,13,4,5,6] 4 [12,0,1,10,3] 0
def a311 : Tr := Tr.leaf [2,3,13] 1 [12,15,6,5] 2
def a312 : Tr := Tr.leaf [2,11,13,4,5,6] 4 [12,0,1,10,3,14] 0
def a313 : Tr := Tr.leaf [2,11,13,4,5,6] 4 [12,0,1,10,3,15] 1
def a314 : Tr := Tr.leaf [2,11,13,4,6,7,8] 0 [12,0,1,10,3,5,14] 0
def a315 : Tr := Tr.leaf [2,11,13,4,6,8] 0 [12,0,1,10,3,5,14] 0
def a316 : Tr := Tr.leaf [2,11,13,4,6,9] 0 [12,0,1,10,3,5,14] 0
def a317 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1] 1
def a318 : Tr := Tr.leaf [2,11,13,4,6,10] 0 [12,0,1,3,5,14] 0
def a319 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9] 1
def a320 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,5,6] 1
def a321 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,6] 1
def a322 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9] 2
def a323 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9] 3
def a324 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,11,13,4,5,6] 1
def a325 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9] 0
def a326 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,13,4,5,6] 1
def a327 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,14,6] 1
def a328 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,15] 1
def a329 : Tr := Tr.leaf [2,3,6,10] 0 [12,0,1,4,5,14] 0
def a330 : Tr := Tr.leaf [2,11,13,4,5,14,1] 0 [12,15,6,10,3] 0
def a331 : Tr := Tr.leaf [2,11,13,4,5,6,0,7,8] 0 [12,15,1,10,3] 0
def a332 : Tr := Tr.leaf [2,3,5,14,15,11] 1 [12,0,1,4,6] 1
def a333 : Tr := Tr.leaf [2,3,5,14,15,13] 1 [12,0,1,4,6] 1
def a334 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,4,5] 2
def a335 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,4,5] 3
def a336 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,4,5] 0
def a337 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,4,5,15] 1
def a338 : Tr := Tr.leaf [2,3,15,6,10] 0 [12,0,1,4,5,14] 0
def a339 : Tr := Tr.leaf [2,3,4,6,10] 0 [12,0,1,5,14] 0
def a340 : Tr := Tr.leaf [2,3,4,5,14,0,7,8] 0 [12,15,6,1] 2
def a341 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,9,11,13,4,6] 1
def a342 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,9,13,4,6] 1
def a343 : Tr := Tr.leaf [2,3,4,5,14] 0 [12,0,1,6] 1
def a344 : Tr := Tr.leaf [2,3,4,5,14] 1 [12,0,1,6] 1
def a345 : Tr := Tr.leaf [2,3,4,5,14] 2 [12,0,1,6] 1
def a346 : Tr := Tr.leaf [2,3,4,5,14] 3 [12,0,1,6] 1
def a347 : Tr := Tr.leaf [2,3,4,5,14,7,8] 0 [12,0,1,6] 1
def a348 : Tr := Tr.leaf [2,3,4,5,14,8] 0 [12,0,1,6] 1
def a349 : Tr := Tr.leaf [2,3,4,5,14,9] 0 [12,0,1,6] 1
def a350 : Tr := Tr.leaf [2,3,4,5,14,10] 0 [12,0,1,6] 1
def a351 : Tr := Tr.leaf [2,3,4,5,14,11] 1 [12,0,1,6] 1
def a352 : Tr := Tr.leaf [2,3,4,5,14,13] 1 [12,0,1,6] 1
def a353 : Tr := Tr.leaf [2,3,4,5,14,15] 0 [12,0,1,6] 1
def a354 : Tr := Tr.leaf [2,3,4,5,14,15] 1 [12,0,1,6] 1
def a355 : Tr := Tr.leaf [2,3,4,5,14,15] 2 [12,0,1,6] 1
def a356 : Tr := Tr.leaf [2,3,4,5,14,15] 3 [12,0,1,6] 1
def a357 : Tr := Tr.leaf [2,3,4,5,14,15,7,8] 0 [12,0,1,6] 1
def a358 : Tr := Tr.leaf [2,3,4,5,14,15,8] 0 [12,0,1,6] 1
def a359 : Tr := Tr.leaf [2,3,4,5,14,15,9] 0 [12,0,1,6] 1
def a360 : Tr := Tr.leaf [2,3,4,5,14,15,10] 0 [12,0,1,6] 1
def a361 : Tr := Tr.leaf [2,3,4,5,14,15,11] 1 [12,0,1,6] 1
def a362 : Tr := Tr.leaf [2,3,4,5,14,15,13] 1 [12,0,1,6] 1
def a363 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,7] 2
def a364 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,8,9] 2
def a365 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,9] 2
def a366 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4] 1
def a367 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4] 2
def a368 : Tr := Tr.leaf [2,0,1] 0 [12,15,6,10,3,4] 4
def a369 : Tr := Tr.leaf [2,1] 0 [12,15,6,10,3,4] 4
def a370 : Tr := Tr.leaf [2,4,6,10] 0 [12,0,1,11,3,5,14] 0
def a371 : Tr := Tr.leaf [2,5,6,10] 0 [12,0,1,11,3,4] 4
def a372 : Tr := Tr.leaf [2,6,10] 0 [12,0,1,11,3,4] 4
def a373 : Tr := Tr.leaf [2,7,1] 0 [12,15,6,10,3,4] 4
def a374 : Tr := Tr.leaf [2,8] 0 [12,0,1,10,3,4] 4
def a375 : Tr := Tr.leaf [2,9,1] 0 [12,15,6,10,3,4] 4
def a376 : Tr := Tr.leaf [2,10] 0 [12,0,1,11,3,4] 4
def a377 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13] 1
def a378 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13] 2
def a379 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,5,6] 1
def a380 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,6] 1
def a381 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,7] 2
def a382 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,8,9] 2
def a383 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,9] 2
def a384 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11] 1
def a385 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11] 2
def a386 : Tr := Tr.leaf [2,3,5,14,0,1] 0 [12,15,6,10,4] 2
def a387 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,9,11,4,6] 1
def a388 : Tr := Tr.leaf [2,3,0,1] 0 [12,15,6,10,4,5] 2
def a389 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,11,4,5,6] 1
def a390 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,11,4,5,14] 6
def a391 : Tr := Tr.leaf [2,3,7,1] 0 [12,15,6,10,4,5] 2
def a392 : Tr := Tr.leaf [2,3,8,1] 0 [12,15,6,10,4,5] 2
def a393 : Tr := Tr.leaf [2,3,9,1] 0 [12,15,6,10,4,5] 2
def a394 : Tr := Tr.leaf [2,3,10] 0 [12,0,1,11,4,5,6] 1
def a395 : Tr := Tr.leaf [2,3,5,0,1] 0 [12,15,6,10,4] 2
def a396 : Tr := Tr.leaf [2,3,5,1] 0 [12,0,7,8,9,11,4,6] 1
def a397 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,4,5] 6
def a398 : Tr := Tr.leaf [2,3,5,7,1] 0 [12,15,6,10,4] 2
def a399 : Tr := Tr.leaf [2,3,5,8,1] 0 [12,15,6,10,4] 2
def a400 : Tr := Tr.leaf [2,3,5,9,1] 0 [12,15,6,10,4] 2
def a401 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,1,11,4,6] 1
def a402 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,4,5] 0
def a403 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,4,5,15] 1
def a404 : Tr := Tr.leaf [2,3,15,6,1] 0 [12,0,7,8,9,11,4,5,14] 6
def a405 : Tr := Tr.leaf [2,3,5,14,7,1] 0 [12,15,6,10,4] 2
def a406 : Tr := Tr.leaf [2,3,5,14,8,1] 0 [12,15,6,10,4] 2
def a407 : Tr := Tr.leaf [2,3,5,14,9,1] 0 [12,15,6,10,4] 2
def a408 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,1,11,4,6] 1
def a409 : Tr := Tr.leaf [2,3,5,14,15,1] 0 [12,0,7,8,9,11,4,6] 1
def a410 : Tr := Tr.leaf [2,11,13,10] 0 [12,15,4,3] 2
def a411 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,1,11,4,6] 1
def a412 : Tr := Tr.leaf [2,3,5,14,15,11] 1 [12,0,1,10,4,6] 1
def a413 : Tr := Tr.leaf [2,3,5,14,15,13] 1 [12,0,1,10,4,6] 1
def a414 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,11,13] 3
def a415 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,13] 3
def a416 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,3,5,14] 0
def a417 : Tr := Tr.leaf [2,11,13,10] 0 [12,0,7,8,4,3] 4
def a418 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,10,3,5,14] 0
def a419 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,11,4,5,14] 0
def a420 : Tr := Tr.leaf [2,3,9,1] 0 [12,0,7,8,11,4,5,6] 1
def a421 : Tr := Tr.leaf [2,3,5,14,9,1] 0 [12,0,7,8,11,4,6] 1
def a422 : Tr := Tr.leaf [2,3,5,14,15,9,1] 0 [12,0,7,8,11,4,6] 1
def a423 : Tr := Tr.leaf [2,3,5,9,1] 0 [12,0,7,8,11,4,6] 1
def a424 : Tr := Tr.leaf [2,3,15,6,1] 0 [12,0,7,8,9,11,4,5,14] 0
def a425 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,13,3,5,14] 0
def a426 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,5,6] 1
def a427 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,6] 1
def a428 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,7] 2
def a429 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,8,9] 2
def a430 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,9] 2
def a431 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,0,7,8,9,11,10,4,6] 1
def a432 : Tr := Tr.leaf [2,3,1] 0 [12,0,7,8,9,11,10,4,5,6] 1
def a433 : Tr := Tr.leaf [2,3,6,1] 0 [12,0,7,8,9,11,10,4,5,14] 7
def a434 : Tr := Tr.leaf [2,3,10] 0 [12,0,1,11,13,4,5,6] 1
def a435 : Tr := Tr.leaf [2,3,5,1] 0 [12,0,7,8,9,11,10,4,6] 1
def a436 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,10,4,5] 7
def a437 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,1,11,13,4,6] 1
def a438 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,10,4,5] 0
def a439 : Tr := Tr.leaf [2,3,14,6,1] 0 [12,0,7,8,9,11,10,4,5,15] 1
def a440 : Tr := Tr.leaf [2,3,15,6,1] 0 [12,0,7,8,9,11,10,4,5,14] 7
def a441 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,1,11,13,4,6] 1
def a442 : Tr := Tr.leaf [2,3,5,14,15,1] 0 [12,0,7,8,9,11,10,4,6] 1
def a443 : Tr := Tr.leaf [2,11,10] 0 [12,15,4,3] 2
def a444 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,1,11,13,4,6] 1
def a445 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,10,11] 3
def a446 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,3,4] 4
def a447 : Tr := Tr.leaf [2,3,9,1] 0 [12,0,7,8,11,10,4,5,6] 1
def a448 : Tr := Tr.leaf [2,3,5,9,1] 0 [12,0,7,8,11,10,4,6] 1
def a449 : Tr := Tr.leaf [2,3,5,14,9,1] 0 [12,0,7,8,11,10,4,6] 1
def a450 : Tr := Tr.leaf [2,3,5,14,15,9,1] 0 [12,0,7,8,11,10,4,6] 1
def a451 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,13,3,4] 5
def a452 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,14,6] 1
def a453 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,15] 1
def a454 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,9,13,3,5,14] 0
def a455 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,9,13,3,4] 6
def a456 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13] 3
def a457 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,14,6] 1
def a458 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,11,13,15] 1
def a459 : Tr := Tr.leaf [2,13,4,6,10] 0 [12,0,1,11,3,5,14] 0
def a460 : Tr := Tr.leaf [2,14,6,10] 0 [12,0,1,11,3,4] 4
def a461 : Tr := Tr.leaf [2,15,6,10] 0 [12,0,1,11,3,4] 4
def a462 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4,7] 2
def a463 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4,8,9] 2
def a464 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4,9] 2
def a465 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11] 1
def a466 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11] 2
def a467 : Tr := Tr.leaf [2,11] 0 [12,0,1,10,3,4,5,6] 1
def a468 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13] 1
def a469 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13] 2
def a470 : Tr := Tr.leaf [2,11,13] 0 [12,0,1,10,3,4,5,6] 1
def a471 : Tr := Tr.leaf [2,3,4,6,10] 0 [12,0,1,11,13,5,14] 0
def a472 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,1,11,13,6] 1
def a473 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13,7] 2
def a474 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13,8,9] 2
def a475 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13,9] 2
def a476 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,9,3,5,14] 0
def a477 : Tr := Tr.leaf [2,11,13,10] 0 [12,0,7,8,9,4,5,6] 1
def a478 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,7,8,9,6] 1
def a479 : Tr := Tr.leaf [2,11,4,6,1] 0 [12,0,7,8,9,10,3,5,14] 0
def a480 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8] 1
def a481 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 1
def a482 : Tr := Tr.leaf [2,3,4,5,14,0,7,8] 0 [12,15,6,1,10] 3
def a483 : Tr := Tr.leaf [2,3,4,5,14] 0 [12,0,1,10] 2
def a484 : Tr := Tr.leaf [2,3,4,5,14] 1 [12,0,1,10] 2
def a485 : Tr := Tr.leaf [2,3,4,5,14] 2 [12,0,1,10] 2
def a486 : Tr := Tr.leaf [2,3,4,5,14] 3 [12,0,1,10] 2
def a487 : Tr := Tr.leaf [2,3,4,5,14,7,8] 0 [12,0,1,10] 2
def a488 : Tr := Tr.leaf [2,3,4,5,14,8] 0 [12,0,1,10] 2
def a489 : Tr := Tr.leaf [2,3,4,5,14,9] 0 [12,0,1,10] 2
def a490 : Tr := Tr.leaf [2,3,5,14,10,1] 0 [12,0,7,8,9,11,4,6] 1
def a491 : Tr := Tr.leaf [2,3,4,5,14,11] 1 [12,0,1,10] 2
def a492 : Tr := Tr.leaf [2,3,4,5,14,13] 1 [12,0,1,10] 2
def a493 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,1,10] 2
def a494 : Tr := Tr.leaf [2,3,4,5,14,15] 0 [12,0,1,10] 2
def a495 : Tr := Tr.leaf [2,3,4,5,14,15] 1 [12,0,1,10] 2
def a496 : Tr := Tr.leaf [2,3,4,5,14,15] 2 [12,0,1,10] 2
def a497 : Tr := Tr.leaf [2,3,4,5,14,15] 3 [12,0,1,10] 2
def a498 : Tr := Tr.leaf [2,3,4,5,14,15,7,8] 0 [12,0,1,10] 2
def a499 : Tr := Tr.leaf [2,3,4,5,14,15,8] 0 [12,0,1,10] 2
def a500 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,9,1,10] 3
def a501 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,10,1] 2
def a502 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,11,13,10,1] 4
def a503 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,13,10,1] 3
def a504 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,11,4,10] 6
def a505 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,11,13,10,5,14] 0
def a506 : Tr := Tr.leaf [2,3,4,5,14,0,1] 0 [12,15,6,10] 2
def a507 : Tr := Tr.leaf [2,3,4,5,14,1] 0 [12,0,7,8,9,11,13,10,6] 1
def a508 : Tr := Tr.leaf [2,3,4,5,14,7,1] 0 [12,15,6,10] 2
def a509 : Tr := Tr.leaf [2,3,4,5,14,8,1] 0 [12,15,6,10] 2
def a510 : Tr := Tr.leaf [2,3,4,5,14,9,1] 0 [12,15,6,10] 2
def a511 : Tr := Tr.leaf [2,3,4,5,14,15,1] 0 [12,0,7,8,9,11,13,10,6] 1
def a512 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 2
def a513 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 3
def a514 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 4
def a515 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 5
def a516 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 0
def a517 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10] 6
def a518 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10,14] 0
def a519 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,13,10,15] 1
def a520 : Tr := Tr.leaf [2,11,13,10] 0 [12,0,7,8,4,5,6] 1
def a521 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,5,14] 0
def a522 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,7,8,6] 1
def a523 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8] 2
def a524 : Tr := Tr.leaf [2,3,4,5,14,9,1] 0 [12,0,7,8,11,13,10,6] 1
def a525 : Tr := Tr.leaf [2,3,4,5,14,15,9,1] 0 [12,0,7,8,11,13,10,6] 1
def a526 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8] 0
def a527 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,14] 0
def a528 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,15] 1
def a529 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13] 3
def a530 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13] 0
def a531 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13,14] 0
def a532 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,13,15] 1
def a533 : Tr := Tr.leaf [2,3,4,6,10] 0 [12,0,1,11,5,14] 0
def a534 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,1,11,6] 1
def a535 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,7] 2
def a536 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,8,9] 2
def a537 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,9] 2
def a538 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,9,3,4,5,6] 1
def a539 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,9,4,5,6] 1
def a540 : Tr := Tr.leaf [2,0,1] 0 [12,15,6,10,3,4,5] 2
def a541 : Tr := Tr.leaf [2,1] 0 [12,0,7,8,9,11,3,4,5,6] 1
def a542 : Tr := Tr.leaf [2,4,6,1] 0 [12,0,7,8,9,11,3,5,14] 0
def a543 : Tr := Tr.leaf [2,5,6,1] 0 [12,0,7,8,9,11,3,4,10] 6
def a544 : Tr := Tr.leaf [2,6,1] 0 [12,0,7,8,9,11,3,4,5,14] 0
def a545 : Tr := Tr.leaf [2,7,1] 0 [12,15,6,10,3,4,5] 2
def a546 : Tr := Tr.leaf [2,8] 0 [12,0,1,10,3,4,5,6] 1
def a547 : Tr := Tr.leaf [2,9,1] 0 [12,15,6,10,3,4,5] 2
def a548 : Tr := Tr.leaf [2,10] 0 [12,0,1,11,3,4,5,6] 1
def a549 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 1
def a550 : Tr := Tr.leaf [2,3,5,14,10,1] 0 [12,0,7,8,9,11,13,4,6] 1
def a551 : Tr := Tr.leaf [2,3,4,5,6,0,7,8] 0 [12,15,11,10,1] 3
def a552 : Tr := Tr.leaf [2,3,4,5,14,15,13] 1 [12,0,1,10] 2
def a553 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,11,10,4] 6
def a554 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,11,10,5,14] 0
def a555 : Tr := Tr.leaf [2,3,4,5,14,1] 0 [12,0,7,8,9,11,10,6] 1
def a556 : Tr := Tr.leaf [2,3,4,5,14,15,1] 0 [12,0,7,8,9,11,10,6] 1
def a557 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 2
def a558 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 3
def a559 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 4
def a560 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 5
def a561 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10] 0
def a562 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,11,10,13,4] 6
def a563 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10,14] 0
def a564 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,10,15] 1
def a565 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,3,4,5,6] 1
def a566 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,4,5,6] 1
def a567 : Tr := Tr.leaf [2,3,4,5,14,9,1] 0 [12,0,7,8,11,10,6] 1
def a568 : Tr := Tr.leaf [2,3,4,5,14,15,9,1] 0 [12,0,7,8,11,10,6] 1
def a569 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,13,3,4,5,6] 1
def a570 : Tr := Tr.leaf [2,13,4,6,1] 0 [12,0,7,8,9,11,3,5,14] 0
def a571 : Tr := Tr.leaf [2,14,6,1] 0 [12,0,7,8,9,11,3,4,10] 6
def a572 : Tr := Tr.leaf [2,15,6,1] 0 [12,0,7,8,9,11,3,4,5,14] 0
def a573 : Tr := Tr.leaf [2,11,10] 0 [12,0,7,8,9,13,3,4,5,6] 1
def a574 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11] 0
def a575 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,14] 0
def a576 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,11,15] 1
def a577 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4] 3
def a578 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4] 0
def a579 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4] 4
def a580 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4,14] 0
def a581 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,11,13,4,15] 1
def a582 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1] 0
def a583 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4] 1
def a584 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4] 2
def a585 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13] 1
def a586 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13] 2
def a587 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,5,6] 1
def a588 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,6] 1
def a589 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,7] 2
def a590 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,8,9] 2
def a591 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,9] 2
def a592 : Tr := Tr.leaf [2,11,0,1] 0 [12,15,6,10,3,4] 4
def a593 : Tr := Tr.leaf [2,11,1] 0 [12,15,6,10,3,4] 4
def a594 : Tr := Tr.leaf [2,11,4,6,10] 0 [12,0,1,13,3,5,14] 0
def a595 : Tr := Tr.leaf [2,11,5,6,10] 0 [12,0,1,13,3,4] 4
def a596 : Tr := Tr.leaf [2,11,6,10] 0 [12,0,1,13,3,4] 4
def a597 : Tr := Tr.leaf [2,11,7,1] 0 [12,15,6,10,3,4] 4
def a598 : Tr := Tr.leaf [2,11,9,1] 0 [12,15,6,10,3,4] 4
def a599 : Tr := Tr.leaf [2,11,10] 0 [12,0,1,13,3,4] 4
def a600 : Tr := Tr.leaf [2,3,1] 0 [12,15,6,10,4,5] 2
def a601 : Tr := Tr.leaf [2,3,6,10] 0 [12,0,1,13,4,5,14] 0
def a602 : Tr := Tr.leaf [2,3,10] 0 [12,0,1,13,4,5,6] 1
def a603 : Tr := Tr.leaf [2,3,5,14,1] 0 [12,15,6,10,4] 2
def a604 : Tr := Tr.leaf [2,3,5,14,10] 0 [12,0,1,13,4,6] 1
def a605 : Tr := Tr.leaf [2,3,5,14,15,10] 0 [12,0,1,13,4,6] 1
def a606 : Tr := Tr.leaf [2,3,5,1] 0 [12,15,6,10,4] 2
def a607 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,13,4,5] 4
def a608 : Tr := Tr.leaf [2,3,5,10] 0 [12,0,1,13,4,6] 1
def a609 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,13,4,5] 0
def a610 : Tr := Tr.leaf [2,3,14,6,10] 0 [12,0,1,13,4,5,15] 1
def a611 : Tr := Tr.leaf [2,3,15,6,10] 0 [12,0,1,13,4,5,14] 0
def a612 : Tr := Tr.leaf [2,11,14,6,10] 0 [12,0,1,13,3,4] 4
def a613 : Tr := Tr.leaf [2,11,15,6,10] 0 [12,0,1,13,3,4] 4
def a614 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,11] 3
def a615 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,14,6] 1
def a616 : Tr := Tr.leaf [2,3,4] 1 [12,0,1,13,15] 1
def a617 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,7] 2
def a618 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,8,9] 2
def a619 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,9] 2
def a620 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13] 1
def a621 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13] 2
def a622 : Tr := Tr.leaf [2,3,4,6,10] 0 [12,0,1,13,5,14] 0
def a623 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,1,13,6] 1
def a624 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,7] 2
def a625 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,8,9] 2
def a626 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,9] 2
def a627 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11] 1
def a628 : Tr := Tr.leaf [2,11,1] 0 [12,15,6,10,3,4,5] 2
def a629 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,11,5,14] 0
def a630 : Tr := Tr.leaf [2,3,4,10] 0 [12,0,7,8,9,11,6] 1
def a631 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11] 2
def a632 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11] 3
def a633 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11] 4
def a634 : Tr := Tr.leaf [2,11,10] 0 [12,0,1,13,3,4,5,6] 1
def a635 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11] 0
def a636 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,14] 0
def a637 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,11,15] 1
def a638 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 1
def a639 : Tr := Tr.leaf [2,3,5,14,10,1] 0 [12,0,7,8,9,13,4,6] 1
def a640 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,8,9,13,4,10] 6
def a641 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,13,10,5,14] 0
def a642 : Tr := Tr.leaf [2,3,4,5,14,1] 0 [12,0,7,8,9,13,10,6] 1
def a643 : Tr := Tr.leaf [2,3,4,5,14,15,1] 0 [12,0,7,8,9,13,10,6] 1
def a644 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 2
def a645 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 3
def a646 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 4
def a647 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10,11] 5
def a648 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 0
def a649 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10] 5
def a650 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10,14] 0
def a651 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,8,9,13,10,15] 1
def a652 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,11] 3
def a653 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13] 0
def a654 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,14] 0
def a655 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,13,15] 1
def a656 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,11] 3
def a657 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4] 0
def a658 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4] 3
def a659 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,14] 0
def a660 : Tr := Tr.leaf [2,3,5,6,10] 0 [12,0,1,13,4,15] 1
def a661 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,14] 0
def a662 : Tr := Tr.leaf [2,3,4,5,6,10] 0 [12,0,1,15] 1
def a663 : Tr := Tr.leaf [2,11,13,4,6] 1 [12,0,1,10,3,5,14] 0
def a664 : Tr := Tr.leaf [2,3,4,5,0,1] 0 [12,15,6] 0
def a665 : Tr := Tr.leaf [2,3,4,5,1] 0 [12,15,6] 0
def a666 : Tr := Tr.leaf [2,3,4,5] 0 [12,15,6] 0
def a667 : Tr := Tr.leaf [2,3,4,5] 1 [12,15,6] 0
def a668 : Tr := Tr.leaf [2,3,4,5] 2 [12,15,6] 0
def a669 : Tr := Tr.leaf [2,3,4,5,7,1] 0 [12,15,6] 0
def a670 : Tr := Tr.leaf [2,3,4,5,8] 0 [12,15,6] 0
def a671 : Tr := Tr.leaf [2,3,4,5,9,1] 0 [12,15,6] 0
def a672 : Tr := Tr.leaf [2,3,4,5,10] 0 [12,15,6] 0
def a673 : Tr := Tr.leaf [2,3,4,5,11] 1 [12,15,6] 0
def a674 : Tr := Tr.leaf [2,3,4,5,14,0,1] 0 [12,15,6] 0
def a675 : Tr := Tr.leaf [2,3,4,5,14,1] 0 [12,15,6] 0
def a676 : Tr := Tr.leaf [2,3,4,5,14] 0 [12,15,6] 0
def a677 : Tr := Tr.leaf [2,3,4,5,14] 1 [12,15,6] 0
def a678 : Tr := Tr.leaf [2,3,4,5,14] 2 [12,15,6] 0
def a679 : Tr := Tr.leaf [2,3,4,5,14] 3 [12,15,6] 0
def a680 : Tr := Tr.leaf [2,3,4,5,14,7,1] 0 [12,15,6] 0
def a681 : Tr := Tr.leaf [2,3,4,5,14,8] 0 [12,15,6] 0
def a682 : Tr := Tr.leaf [2,3,4,5,14,9,1] 0 [12,15,6] 0
def a683 : Tr := Tr.leaf [2,3,4,5,14,10] 0 [12,15,6] 0
def a684 : Tr := Tr.leaf [2,3,4,5,14,11] 1 [12,15,6] 0
def a685 : Tr := Tr.leaf [2,3,4,5,14,13] 1 [12,15,6] 0
def a686 : Tr := Tr.leaf [2,3,4,0,1] 0 [12,15,6] 0
def a687 : Tr := Tr.leaf [2,3,4,1] 0 [12,15,6] 0
def a688 : Tr := Tr.leaf [2,3,4] 0 [12,15,6] 0
def a689 : Tr := Tr.leaf [2,3,4] 1 [12,15,6] 0
def a690 : Tr := Tr.leaf [2,3,4,7,1] 0 [12,15,6] 0
def a691 : Tr := Tr.leaf [2,3,4,8] 0 [12,15,6] 0
def a692 : Tr := Tr.leaf [2,3,4,9,1] 0 [12,15,6] 0
def a693 : Tr := Tr.leaf [2,3,4,10] 0 [12,15,6] 0
def a694 : Tr := Tr.leaf [2,3,4,11] 1 [12,15,6] 0
def a695 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,9,3,5] 0
def a696 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,8,9,5] 0
def a697 : Tr := Tr.leaf [2,11,13,4,6,0] 0 [12,15,7,1,10,3,5] 0
def a698 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,3,5] 0
def a699 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,4] 0
def a700 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,5] 0
def a701 : Tr := Tr.leaf [2,3,4,5,14,15,7,1] 0 [12,0,6] 1
def a702 : Tr := Tr.leaf [2,3,4,5,14,15,7,1] 0 [12,0,8,9,6] 1
def a703 : Tr := Tr.leaf [2,3,4,5,14,15,7,1] 0 [12,0,9,6] 1
def a704 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,10,3,5] 0
def a705 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,11,13,4] 0
def a706 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0] 0
def a707 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,13,4] 0
def a708 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,14] 0
def a709 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,15] 1
def a710 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7] 1
def a711 : Tr := Tr.leaf [2,11,13,4,6,0,7] 0 [12,15,8,9,1,10,3,5] 0
def a712 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,3,5] 0
def a713 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,4] 0
def a714 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,5] 0
def a715 : Tr := Tr.leaf [2,3,4,5,14,15,8] 0 [12,0,7,6] 1
def a716 : Tr := Tr.leaf [2,3,4,5,14,15,8] 0 [12,0,7,9,6] 1
def a717 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,10,3,5] 0
def a718 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,11,13,4] 0
def a719 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7] 0
def a720 : Tr := Tr.leaf [2,3,5,6,1] 0 [12,0,7,13,4] 0
def a721 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,14] 0
def a722 : Tr := Tr.leaf [2,3,4,5,6,1] 0 [12,0,7,15] 1
def a723 : Tr := Tr.leaf [2,11,13,4,6,0,7,8] 0 [12,15,9,1,10,3,5] 0
def a724 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,8,9,10,3,5] 0
def a725 : Tr := Tr.leaf [2,3,4,13] 1 [12,15,6] 0
def a726 : Tr := Tr.leaf [2,11,13,4,6,0,7,8] 0 [12,15,1,10,3,5] 0
def a727 : Tr := Tr.leaf [2,11,13,4,14,15] 0 [12,0,1,10,3,5,6] 1
def a728 : Tr := Tr.leaf [2,11,13,4,6,0,1] 0 [12,15,3,5] 0
def a729 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,4,14] 0
def a730 : Tr := Tr.leaf [2,3,4,6,0,1] 0 [12,15,5] 0
def a731 : Tr := Tr.leaf [2,11,13,4,14,15,7,8] 0 [12,0,1,10,3,5,6] 1
def a732 : Tr := Tr.leaf [2,11,13,4,14,15,8] 0 [12,0,1,10,3,5,6] 1
def a733 : Tr := Tr.leaf [2,11,13,4,6,0,1] 0 [12,15,10,3,5] 0
def a734 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,11,13,4,14] 0
def a735 : Tr := Tr.leaf [2,3,5,6,0,1] 0 [12,15,13,4,14] 0
def a736 : Tr := Tr.leaf [2,3,4,5,13] 1 [12,15,6] 0
def a737 : Tr := Tr.leaf [2,11,13,4,6,0] 0 [12,15,7,1,10,3,5,14] 0
def a738 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,3,5,14] 0
def a739 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,5,14] 0
def a740 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,10,3,5,14] 0
def a741 : Tr := Tr.leaf [2,11,13,4,6,0,7] 0 [12,15,8,9,1,10,3,5,14] 0
def a742 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,3,5,14] 0
def a743 : Tr := Tr.leaf [2,3,4,6,1] 0 [12,0,7,5,14] 0
def a744 : Tr := Tr.leaf [2,11,13,4,6,1] 0 [12,0,7,10,3,5,14] 0
def a745 : Tr := Tr.leaf [2,11,13,4,6] 2 [12,0,1,10,3,5,14] 0
def a746 : Tr := Tr.leaf [2,3,4,5,0,1] 0 [12,15,6,14] 2
def a747 : Tr := Tr.leaf [2,3,4,5,1] 0 [12,15,6,14] 2
def a748 : Tr := Tr.leaf [2,3,4,5] 0 [12,15,6,14] 2
def a749 : Tr := Tr.leaf [2,3,4,5] 1 [12,15,6,14] 2
def a750 : Tr := Tr.leaf [2,3,4,5] 2 [12,15,6,14] 2
def a751 : Tr := Tr.leaf [2,3,4,5,7,1] 0 [12,15,6,14] 2
def a752 : Tr := Tr.leaf [2,3,4,5,8] 0 [12,15,6,14] 2
def a753 : Tr := Tr.leaf [2,3,4,5,9,1] 0 [12,15,6,14] 2
def a754 : Tr := Tr.leaf [2,3,4,5,10] 0 [12,15,6,14] 2
def a755 : Tr := Tr.leaf [2,3,4,5,11] 1 [12,15,6,14] 2
def a756 : Tr := Tr.leaf [2,11,13,4,6,14] 4 [12,0,1,10,3,5] 0
def a757 : Tr := Tr.leaf [2,3,4,5,13] 1 [12,15,6,14] 2
def a758 : Tr := Tr.leaf [2,11,13,4,6,14] 4 [12,0,1,10,3,5,15] 1
def a759 : Tr := Tr.leaf [2,11,13,4,6,15] 4 [12,0,1,10,3,5,14] 0

def T1 : Tr :=
(B 1 0 a20
(B 1 3 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 3 0 a23
(B 3 1 a24
(B 3 2 a25
(B 3 6 a26
(B 3 7 a27
(B 3 8 a28
(B 3 9 a29
(B 3 10 a30
(B 3 11 a31
(B 3 12 (B 14 0 a32
(B 14 1 a33
(B 14 2 a34
(B 14 3 a35
(B 14 4 a36
(B 14 5 a37
(B 14 7 a38
(B 14 8 a39
(B 14 9 a40
(B 14 10 a41
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a44
(B 15 2 a45
(B 15 3 a46
(B 15 4 a47
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a51
(B 15 10 a52
(B 15 11 a53
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a58
(B 5 1 a59
(B 5 2 a60
(B 5 3 a61
(B 5 4 a62
(B 5 7 a63
(B 5 8 a64
(B 5 9 a65
(B 5 10 a66
(B 5 11 a67
(B 5 12 a68
(B 5 13 a69
(B 5 15 a70
(X 5))))))))))))))
(B 3 15 a71
(X 3))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a75
(B 10 9 a76
(B 10 11 a77
(B 10 12 a78
(B 10 13 a79
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 1 4 (B 3 0 a82
(B 3 1 a24
(B 3 2 a83
(B 3 6 a26
(B 3 7 a84
(B 3 8 a85
(B 3 9 a86
(B 3 10 a87
(B 3 11 a88
(B 3 12 (B 14 0 a89
(B 14 1 a33
(B 14 2 a90
(B 14 3 a91
(B 14 4 a92
(B 14 5 a93
(B 14 7 a94
(B 14 8 a95
(B 14 9 a96
(B 14 10 a97
(B 14 11 a98
(B 14 13 a99
(B 14 15 (B 15 1 a44
(B 15 2 a100
(B 15 3 a101
(B 15 4 a102
(B 15 5 a48
(B 15 7 a103
(B 15 8 a104
(B 15 9 a105
(B 15 10 a106
(B 15 11 a53
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a107
(B 3 14 (B 5 0 a108
(B 5 1 a59
(B 5 2 a109
(B 5 3 a110
(B 5 4 a62
(B 5 7 a111
(B 5 8 a112
(B 5 9 a113
(B 5 10 a114
(B 5 11 a115
(B 5 12 a68
(B 5 13 a116
(B 5 15 a70
(X 5))))))))))))))
(B 3 15 a71
(X 3))))))))))))))
(B 1 5 a117
(B 1 6 a118
(B 1 7 a119
(B 1 8 a120
(B 1 9 a121
(B 1 11 a122
(B 1 12 a123
(B 1 13 a124
(B 1 14 a125
(B 1 15 a126
(X 1))))))))))))))

def T2 : Tr :=
(B 1 0 a20
(B 1 3 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 3 0 a23
(B 3 1 a24
(B 3 2 a25
(B 3 6 a26
(B 3 7 a27
(B 3 8 a28
(B 3 9 a29
(B 3 10 a30
(B 3 11 a31
(B 3 12 (B 14 0 a32
(B 14 1 a33
(B 14 2 a34
(B 14 3 a35
(B 14 4 a133
(B 14 5 a37
(B 14 7 a38
(B 14 8 a39
(B 14 9 a40
(B 14 10 a41
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a44
(B 15 2 a45
(B 15 3 a46
(B 15 4 a134
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a51
(B 15 10 a52
(B 15 11 a135
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a58
(B 5 1 a59
(B 5 2 a60
(B 5 3 a61
(B 5 4 a62
(B 5 7 a63
(B 5 8 a64
(B 5 9 a65
(B 5 10 a66
(B 5 11 a67
(B 5 12 a68
(B 5 13 a69
(B 5 15 a70
(X 5))))))))))))))
(B 3 15 a71
(X 3))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a75
(B 10 9 a76
(B 10 11 a136
(B 10 12 a78
(B 10 13 a79
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 1 4 (B 3 0 a82
(B 3 1 a24
(B 3 2 a83
(B 3 6 a26
(B 3 7 a84
(B 3 8 a85
(B 3 9 a86
(B 3 10 a87
(B 3 11 a88
(B 3 12 (B 14 0 a89
(B 14 1 a33
(B 14 2 a90
(B 14 3 a91
(B 14 4 a137
(B 14 5 a93
(B 14 7 a94
(B 14 8 a95
(B 14 9 a96
(B 14 10 a97
(B 14 11 a98
(B 14 13 a99
(B 14 15 (B 15 1 a44
(B 15 2 a100
(B 15 3 a101
(B 15 4 a138
(B 15 5 a48
(B 15 7 a103
(B 15 8 a104
(B 15 9 a105
(B 15 10 a106
(B 15 11 a135
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a107
(B 3 14 (B 5 0 a108
(B 5 1 a59
(B 5 2 a109
(B 5 3 a110
(B 5 4 a62
(B 5 7 a111
(B 5 8 a112
(B 5 9 a113
(B 5 10 a114
(B 5 11 a115
(B 5 12 a68
(B 5 13 a116
(B 5 15 a70
(X 5))))))))))))))
(B 3 15 a71
(X 3))))))))))))))
(B 1 5 a117
(B 1 6 a118
(B 1 7 a119
(B 1 8 a120
(B 1 9 a121
(B 1 11 a139
(B 1 12 a123
(B 1 13 a124
(B 1 14 a125
(B 1 15 a126
(X 1))))))))))))))

def T3 : Tr :=
(B 1 0 a20
(B 1 3 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 3 0 a23
(B 3 1 a144
(B 3 2 a25
(B 3 6 a145
(B 3 7 a27
(B 3 8 a28
(B 3 9 a146
(B 3 10 a147
(B 3 11 a31
(B 3 12 (B 14 0 a32
(B 14 1 a148
(B 14 2 a34
(B 14 3 a35
(B 14 4 a36
(B 14 5 a37
(B 14 7 a38
(B 14 8 a39
(B 14 9 a149
(B 14 10 a150
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a151
(B 15 2 a45
(B 15 3 a46
(B 15 4 a47
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a152
(B 15 10 a153
(B 15 11 a53
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a58
(B 5 1 a154
(B 5 2 a60
(B 5 3 a61
(B 5 4 a155
(B 5 7 a63
(B 5 8 a64
(B 5 9 a156
(B 5 10 a157
(B 5 11 a67
(B 5 12 a158
(B 5 13 a69
(B 5 15 a159
(X 5))))))))))))))
(B 3 15 a160
(X 3))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a161
(B 10 9 a76
(B 10 11 a77
(B 10 12 a78
(B 10 13 a79
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 1 4 (B 3 0 a82
(B 3 1 a144
(B 3 2 a83
(B 3 6 a145
(B 3 7 a84
(B 3 8 a85
(B 3 9 a146
(B 3 10 a87
(B 3 11 a88
(B 3 12 (B 14 0 a89
(B 14 1 a148
(B 14 2 a90
(B 14 3 a91
(B 14 4 a92
(B 14 5 a93
(B 14 7 a94
(B 14 8 a95
(B 14 9 a149
(B 14 10 a97
(B 14 11 a98
(B 14 13 a99
(B 14 15 (B 15 1 a151
(B 15 2 a100
(B 15 3 a101
(B 15 4 a102
(B 15 5 a48
(B 15 7 a103
(B 15 8 a104
(B 15 9 a152
(B 15 10 a106
(B 15 11 a53
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a107
(B 3 14 (B 5 0 a108
(B 5 1 a154
(B 5 2 a109
(B 5 3 a110
(B 5 4 a155
(B 5 7 a111
(B 5 8 a112
(B 5 9 a156
(B 5 10 a114
(B 5 11 a115
(B 5 12 a158
(B 5 13 a116
(B 5 15 a159
(X 5))))))))))))))
(B 3 15 a160
(X 3))))))))))))))
(B 1 5 a117
(B 1 6 a118
(B 1 7 a119
(B 1 8 a162
(B 1 9 a121
(B 1 11 a122
(B 1 12 a123
(B 1 13 a124
(B 1 14 a125
(B 1 15 a126
(X 1))))))))))))))

def T4 : Tr :=
(B 1 0 a20
(B 1 3 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 3 0 a23
(B 3 1 a144
(B 3 2 a25
(B 3 6 a145
(B 3 7 a27
(B 3 8 a28
(B 3 9 a146
(B 3 10 a147
(B 3 11 a31
(B 3 12 (B 14 0 a32
(B 14 1 a148
(B 14 2 a34
(B 14 3 a35
(B 14 4 a133
(B 14 5 a37
(B 14 7 a38
(B 14 8 a39
(B 14 9 a149
(B 14 10 a150
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a151
(B 15 2 a45
(B 15 3 a46
(B 15 4 a134
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a152
(B 15 10 a153
(B 15 11 a135
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a58
(B 5 1 a154
(B 5 2 a60
(B 5 3 a61
(B 5 4 a155
(B 5 7 a63
(B 5 8 a64
(B 5 9 a156
(B 5 10 a157
(B 5 11 a67
(B 5 12 a158
(B 5 13 a69
(B 5 15 a159
(X 5))))))))))))))
(B 3 15 a160
(X 3))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a161
(B 10 9 a76
(B 10 11 a136
(B 10 12 a78
(B 10 13 a79
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 1 4 (B 3 0 a82
(B 3 1 a144
(B 3 2 a83
(B 3 6 a145
(B 3 7 a84
(B 3 8 a85
(B 3 9 a146
(B 3 10 a87
(B 3 11 a88
(B 3 12 (B 14 0 a89
(B 14 1 a148
(B 14 2 a90
(B 14 3 a91
(B 14 4 a137
(B 14 5 a93
(B 14 7 a94
(B 14 8 a95
(B 14 9 a149
(B 14 10 a97
(B 14 11 a98
(B 14 13 a99
(B 14 15 (B 15 1 a151
(B 15 2 a100
(B 15 3 a101
(B 15 4 a138
(B 15 5 a48
(B 15 7 a103
(B 15 8 a104
(B 15 9 a152
(B 15 10 a106
(B 15 11 a135
(B 15 12 a54
(B 15 13 a55
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a107
(B 3 14 (B 5 0 a108
(B 5 1 a154
(B 5 2 a109
(B 5 3 a110
(B 5 4 a155
(B 5 7 a111
(B 5 8 a112
(B 5 9 a156
(B 5 10 a114
(B 5 11 a115
(B 5 12 a158
(B 5 13 a116
(B 5 15 a159
(X 5))))))))))))))
(B 3 15 a160
(X 3))))))))))))))
(B 1 5 a117
(B 1 6 a118
(B 1 7 a119
(B 1 8 a162
(B 1 9 a121
(B 1 11 a139
(B 1 12 a123
(B 1 13 a124
(B 1 14 a125
(B 1 15 a126
(X 1))))))))))))))

def T5 : Tr :=
(B 9 0 a4
(B 9 3 a5
(B 9 4 (B 13 0 a6
(B 13 1 a7
(B 13 2 a8
(B 13 5 a9
(B 13 6 a10
(B 13 7 a11
(B 13 8 a12
(B 13 9 a13
(B 13 10 a14
(B 13 11 a15
(B 13 12 (B 8 0 a16
(B 8 1 (B 11 0 a17
(B 11 1 a18
(B 11 2 a19
(B 11 4 T1
(B 11 5 a127
(B 11 6 a128
(B 11 7 a129
(B 11 8 a130
(B 11 9 a131
(B 11 10 a132
(B 11 12 T2
(B 11 14 a140
(B 11 15 a141
(X 11))))))))))))))
(B 8 3 a142
(B 8 4 (B 11 0 a17
(B 11 1 a143
(B 11 2 a19
(B 11 4 T3
(B 11 5 a163
(B 11 6 a164
(B 11 7 a129
(B 11 8 a165
(B 11 9 a166
(B 11 10 a167
(B 11 12 T4
(B 11 14 a168
(B 11 15 a169
(X 11))))))))))))))
(B 8 5 a170
(B 8 6 a171
(B 8 7 a172
(B 8 10 a173
(B 8 11 a174
(B 8 12 a175
(B 8 13 a176
(B 8 14 a177
(B 8 15 a178
(X 8))))))))))))))
(B 13 14 a179
(B 13 15 a180
(X 13))))))))))))))
(B 9 5 a181
(B 9 6 a182
(B 9 7 a183
(B 9 8 a184
(B 9 10 a185
(B 9 11 (B 13 0 a186
(B 13 1 a187
(B 13 2 a8
(B 13 5 a188
(B 13 6 a189
(B 13 7 a190
(B 13 8 a191
(B 13 9 a192
(B 13 10 a193
(B 13 11 a194
(B 13 12 a195
(B 13 14 a196
(B 13 15 a197
(X 13))))))))))))))
(B 9 12 a198
(B 9 13 (B 13 0 a199
(B 13 1 a187
(B 13 2 a8
(B 13 5 a200
(B 13 6 a201
(B 13 7 a202
(B 13 8 a203
(B 13 9 a204
(B 13 10 a193
(B 13 11 a205
(B 13 12 a206
(B 13 14 a207
(B 13 15 a208
(X 13))))))))))))))
(B 9 14 a209
(B 9 15 a210
(X 9))))))))))))))

def T6 : Tr :=
(B 4 0 a1
(B 4 1 a2
(B 4 2 a3
(B 4 3 T5
(B 4 7 a211
(B 4 8 a212
(B 4 9 a213
(B 4 10 a214
(B 4 11 a215
(B 4 12 (B 10 0 a216
(B 10 1 a217
(B 10 4 a218
(B 10 5 a219
(B 10 6 (B 9 0 a220
(B 9 3 a5
(B 9 4 a221
(B 9 5 a222
(B 9 6 (B 14 0 a223
(B 14 1 a224
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a229
(B 14 8 a230
(B 14 9 a231
(B 14 10 a232
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a235
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a242
(B 15 10 a243
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 a250
(B 9 12 a251
(B 9 13 a252
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 10 7 a255
(B 10 8 a256
(B 10 9 a257
(B 10 11 a258
(B 10 12 a259
(B 10 13 a260
(B 10 14 a261
(B 10 15 a262
(X 10))))))))))))))
(B 4 13 a263
(B 4 14 (B 10 0 a216
(B 10 1 a217
(B 10 4 a264
(B 10 5 a219
(B 10 6 (B 14 0 a223
(B 14 1 a265
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a229
(B 14 8 a230
(B 14 9 a231
(B 14 10 a266
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a267
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a242
(B 15 10 a268
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a255
(B 10 8 a256
(B 10 9 a257
(B 10 11 a269
(B 10 12 a259
(B 10 13 a270
(B 10 14 a261
(B 10 15 a262
(X 10))))))))))))))
(B 4 15 (B 15 1 a267
(B 15 2 a271
(B 15 3 a272
(B 15 4 a273
(B 15 5 a274
(B 15 7 a275
(B 15 8 a276
(B 15 9 a277
(B 15 10 a268
(B 15 11 a278
(B 15 12 a245
(B 15 13 a279
(B 15 14 a247
(X 15))))))))))))))
(X 4))))))))))))))

def T7 : Tr :=
(B 8 0 a16
(B 8 1 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 14 0 a386
(B 14 1 a387
(B 14 2 a34
(B 14 3 a35
(B 14 4 (B 3 0 a388
(B 3 1 a389
(B 3 2 a25
(B 3 6 a390
(B 3 7 a391
(B 3 8 a392
(B 3 9 a393
(B 3 10 a394
(B 3 11 a31
(B 3 12 a92
(B 3 13 a57
(B 3 14 (B 5 0 a395
(B 5 1 a396
(B 5 2 a60
(B 5 3 a61
(B 5 4 a397
(B 5 7 a398
(B 5 8 a399
(B 5 9 a400
(B 5 10 a401
(B 5 11 a67
(B 5 12 a402
(B 5 13 a69
(B 5 15 a403
(X 5))))))))))))))
(B 3 15 a404
(X 3))))))))))))))
(B 14 5 a37
(B 14 7 a405
(B 14 8 a406
(B 14 9 a407
(B 14 10 a408
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a409
(B 15 2 a45
(B 15 3 a46
(B 15 4 a410
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a51
(B 15 10 a411
(B 15 11 a412
(B 15 12 a54
(B 15 13 a413
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a75
(B 10 9 a76
(B 10 11 a414
(B 10 12 a78
(B 10 13 a415
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 8 3 a416
(B 8 4 a417
(B 8 5 a170
(B 8 6 a171
(B 8 7 a172
(B 8 10 a418
(B 8 11 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 3 0 a388
(B 3 1 a389
(B 3 2 a25
(B 3 6 a419
(B 3 7 a391
(B 3 8 a28
(B 3 9 a420
(B 3 10 a394
(B 3 11 a31
(B 3 12 (B 14 0 a386
(B 14 1 a387
(B 14 2 a34
(B 14 3 a35
(B 14 4 a92
(B 14 5 a37
(B 14 7 a405
(B 14 8 a39
(B 14 9 a421
(B 14 10 a408
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a409
(B 15 2 a45
(B 15 3 a46
(B 15 4 a102
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a422
(B 15 10 a411
(B 15 11 a412
(B 15 12 a54
(B 15 13 a413
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a395
(B 5 1 a396
(B 5 2 a60
(B 5 3 a61
(B 5 4 a397
(B 5 7 a398
(B 5 8 a64
(B 5 9 a423
(B 5 10 a401
(B 5 11 a67
(B 5 12 a402
(B 5 13 a69
(B 5 15 a403
(X 5))))))))))))))
(B 3 15 a424
(X 3))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a161
(B 10 9 a76
(B 10 11 a414
(B 10 12 a78
(B 10 13 a415
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 8 12 a175
(B 8 13 a425
(B 8 14 a177
(B 8 15 a178
(X 8))))))))))))))

def T8 : Tr :=
(B 8 0 a16
(B 8 1 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 14 0 a386
(B 14 1 a431
(B 14 2 a34
(B 14 3 a35
(B 14 4 (B 3 0 a388
(B 3 1 a432
(B 3 2 a25
(B 3 6 a433
(B 3 7 a391
(B 3 8 a392
(B 3 9 a393
(B 3 10 a434
(B 3 11 a31
(B 3 12 a137
(B 3 13 a57
(B 3 14 (B 5 0 a395
(B 5 1 a435
(B 5 2 a60
(B 5 3 a61
(B 5 4 a436
(B 5 7 a398
(B 5 8 a399
(B 5 9 a400
(B 5 10 a437
(B 5 11 a67
(B 5 12 a438
(B 5 13 a69
(B 5 15 a439
(X 5))))))))))))))
(B 3 15 a440
(X 3))))))))))))))
(B 14 5 a37
(B 14 7 a405
(B 14 8 a406
(B 14 9 a407
(B 14 10 a441
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a442
(B 15 2 a45
(B 15 3 a46
(B 15 4 a443
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a51
(B 15 10 a444
(B 15 11 a412
(B 15 12 a54
(B 15 13 a413
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a75
(B 10 9 a76
(B 10 11 a445
(B 10 12 a78
(B 10 13 a415
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 8 3 a446
(B 8 4 a167
(B 8 5 a170
(B 8 6 a171
(B 8 7 a172
(B 8 10 a173
(B 8 11 (B 10 0 a21
(B 10 1 a22
(B 10 4 (B 14 0 a386
(B 14 1 a431
(B 14 2 a34
(B 14 3 a35
(B 14 4 (B 3 0 a388
(B 3 1 a432
(B 3 2 a25
(B 3 6 a433
(B 3 7 a391
(B 3 8 a28
(B 3 9 a447
(B 3 10 a434
(B 3 11 a31
(B 3 12 a137
(B 3 13 a57
(B 3 14 (B 5 0 a395
(B 5 1 a435
(B 5 2 a60
(B 5 3 a61
(B 5 4 a436
(B 5 7 a398
(B 5 8 a64
(B 5 9 a448
(B 5 10 a437
(B 5 11 a67
(B 5 12 a438
(B 5 13 a69
(B 5 15 a439
(X 5))))))))))))))
(B 3 15 a440
(X 3))))))))))))))
(B 14 5 a37
(B 14 7 a405
(B 14 8 a39
(B 14 9 a449
(B 14 10 a441
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a442
(B 15 2 a45
(B 15 3 a46
(B 15 4 a443
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a450
(B 15 10 a444
(B 15 11 a412
(B 15 12 a54
(B 15 13 a413
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a161
(B 10 9 a76
(B 10 11 a445
(B 10 12 a78
(B 10 13 a415
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))
(B 8 12 a175
(B 8 13 a451
(B 8 14 a177
(B 8 15 a178
(X 8))))))))))))))

def T9 : Tr :=
(B 8 0 a480
(B 8 1 (B 10 0 a481
(B 10 1 (B 14 0 a482
(B 14 1 a387
(B 14 2 a483
(B 14 3 a484
(B 14 4 a485
(B 14 5 a486
(B 14 7 a487
(B 14 8 a488
(B 14 9 a489
(B 14 10 a490
(B 14 11 a491
(B 14 13 a492
(B 14 15 (B 15 1 a493
(B 15 2 a494
(B 15 3 a495
(B 15 4 a496
(B 15 5 a497
(B 15 7 a498
(B 15 8 a499
(B 15 9 a500
(B 15 10 a501
(B 15 11 a502
(B 15 12 a245
(B 15 13 a503
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 4 a504
(B 10 5 a505
(B 10 6 (B 14 0 a506
(B 14 1 a507
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a508
(B 14 8 a509
(B 14 9 a510
(B 14 10 a408
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a511
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a242
(B 15 10 a411
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a512
(B 10 8 a513
(B 10 9 a514
(B 10 11 a515
(B 10 12 a516
(B 10 13 a517
(B 10 14 a518
(B 10 15 a519
(X 10))))))))))))))
(B 8 3 a416
(B 8 4 a520
(B 8 5 a521
(B 8 6 a522
(B 8 7 a523
(B 8 10 a418
(B 8 11 (B 10 0 a481
(B 10 1 (B 14 0 a482
(B 14 1 a387
(B 14 2 a483
(B 14 3 a484
(B 14 4 a485
(B 14 5 a486
(B 14 7 a487
(B 14 8 a488
(B 14 9 a489
(B 14 10 a490
(B 14 11 a491
(B 14 13 a492
(B 14 15 (B 15 1 a493
(B 15 2 a494
(B 15 3 a495
(B 15 4 a496
(B 15 5 a497
(B 15 7 a498
(B 15 8 a499
(B 15 9 a500
(B 15 10 a501
(B 15 11 a502
(B 15 12 a245
(B 15 13 a503
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 4 a504
(B 10 5 a505
(B 10 6 (B 14 0 a506
(B 14 1 a507
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a508
(B 14 8 a230
(B 14 9 a524
(B 14 10 a408
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a511
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a525
(B 15 10 a411
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a512
(B 10 8 a513
(B 10 9 a514
(B 10 11 a515
(B 10 12 a516
(B 10 13 a517
(B 10 14 a518
(B 10 15 a519
(X 10))))))))))))))
(B 8 12 a526
(B 8 13 a425
(B 8 14 a527
(B 8 15 a528
(X 8))))))))))))))

def T10 : Tr :=
(B 8 0 a480
(B 8 1 (B 10 0 a549
(B 10 1 (B 14 0 a482
(B 14 1 a341
(B 14 2 a483
(B 14 3 a484
(B 14 4 a485
(B 14 5 a486
(B 14 7 a487
(B 14 8 a488
(B 14 9 a489
(B 14 10 a550
(B 14 11 a491
(B 14 13 a492
(B 14 15 (B 15 1 a493
(B 15 2 a494
(B 15 3 a495
(B 15 4 a496
(B 15 5 a497
(B 15 7 a498
(B 15 8 a499
(B 15 9 a500
(B 15 10 a501
(B 15 11 a551
(B 15 12 a245
(B 15 13 a552
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 4 a553
(B 10 5 a554
(B 10 6 (B 14 0 a506
(B 14 1 a555
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a508
(B 14 8 a509
(B 14 9 a510
(B 14 10 a441
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a556
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a242
(B 15 10 a444
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a557
(B 10 8 a558
(B 10 9 a559
(B 10 11 a560
(B 10 12 a561
(B 10 13 a562
(B 10 14 a563
(B 10 15 a564
(X 10))))))))))))))
(B 8 3 a565
(B 8 4 a566
(B 8 5 a521
(B 8 6 a522
(B 8 7 a523
(B 8 10 a173
(B 8 11 (B 10 0 a549
(B 10 1 (B 14 0 a482
(B 14 1 a341
(B 14 2 a483
(B 14 3 a484
(B 14 4 a485
(B 14 5 a486
(B 14 7 a487
(B 14 8 a488
(B 14 9 a489
(B 14 10 a550
(B 14 11 a491
(B 14 13 a492
(B 14 15 (B 15 1 a493
(B 15 2 a494
(B 15 3 a495
(B 15 4 a496
(B 15 5 a497
(B 15 7 a498
(B 15 8 a499
(B 15 9 a500
(B 15 10 a501
(B 15 11 a551
(B 15 12 a245
(B 15 13 a552
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 4 a553
(B 10 5 a554
(B 10 6 (B 14 0 a506
(B 14 1 a555
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a508
(B 14 8 a230
(B 14 9 a567
(B 14 10 a441
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a556
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a568
(B 15 10 a444
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a557
(B 10 8 a558
(B 10 9 a559
(B 10 11 a560
(B 10 12 a561
(B 10 13 a562
(B 10 14 a563
(B 10 15 a564
(X 10))))))))))))))
(B 8 12 a526
(B 8 13 a569
(B 8 14 a527
(B 8 15 a528
(X 8))))))))))))))

def T11 : Tr :=
(B 4 0 a366
(B 4 1 a367
(B 4 2 a3
(B 4 3 (B 2 0 a368
(B 2 1 a369
(B 2 4 a370
(B 2 5 a371
(B 2 6 a372
(B 2 7 a373
(B 2 8 a374
(B 2 9 a375
(B 2 10 a376
(B 2 12 (B 13 0 a377
(B 13 1 a378
(B 13 2 a8
(B 13 5 a379
(B 13 6 a380
(B 13 7 a381
(B 13 8 a382
(B 13 9 a383
(B 13 10 (B 9 0 a4
(B 9 3 a5
(B 9 4 a14
(B 9 5 a181
(B 9 6 a182
(B 9 7 a183
(B 9 8 a184
(B 9 10 a185
(B 9 11 (B 11 0 a384
(B 11 1 a385
(B 11 2 a19
(B 11 4 T7
(B 11 5 a426
(B 11 6 a427
(B 11 7 a428
(B 11 8 a429
(B 11 9 a430
(B 11 10 T8
(B 11 12 a139
(B 11 14 a452
(B 11 15 a453
(X 11))))))))))))))
(B 9 12 a198
(B 9 13 (B 11 0 a384
(B 11 1 a385
(B 11 2 a19
(B 11 4 a454
(B 11 5 a426
(B 11 6 a427
(B 11 7 a428
(B 11 8 a429
(B 11 9 a430
(B 11 10 a455
(B 11 12 a139
(B 11 14 a452
(B 11 15 a453
(X 11))))))))))))))
(B 9 14 a209
(B 9 15 a210
(X 9))))))))))))))
(B 13 11 a456
(B 13 12 a122
(B 13 14 a457
(B 13 15 a458
(X 13))))))))))))))
(B 2 13 a459
(B 2 14 a460
(B 2 15 a461
(X 2))))))))))))))
(B 4 7 a462
(B 4 8 a463
(B 4 9 a464
(B 4 10 (B 11 0 a465
(B 11 1 a466
(B 11 2 a467
(B 11 4 (B 13 0 a468
(B 13 1 a469
(B 13 2 a470
(B 13 5 a471
(B 13 6 a472
(B 13 7 a473
(B 13 8 a474
(B 13 9 a475
(B 13 10 (B 9 0 a220
(B 9 3 a476
(B 9 4 a477
(B 9 5 a222
(B 9 6 a478
(B 9 7 a248
(B 9 8 a249
(B 9 10 a479
(B 9 11 T9
(B 9 12 a251
(B 9 13 a454
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 13 11 a529
(B 13 12 a530
(B 13 14 a531
(B 13 15 a532
(X 13))))))))))))))
(B 11 5 a533
(B 11 6 a534
(B 11 7 a535
(B 11 8 a536
(B 11 9 a537
(B 11 10 (B 9 0 a220
(B 9 3 a538
(B 9 4 a539
(B 9 5 a222
(B 9 6 a478
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 (B 2 0 a540
(B 2 1 a541
(B 2 4 a542
(B 2 5 a543
(B 2 6 a544
(B 2 7 a545
(B 2 8 a546
(B 2 9 a547
(B 2 10 a548
(B 2 12 T10
(B 2 13 a570
(B 2 14 a571
(B 2 15 a572
(X 2))))))))))))))
(B 9 12 a251
(B 9 13 a573
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 11 12 a574
(B 11 14 a575
(B 11 15 a576
(X 11))))))))))))))
(B 4 11 a577
(B 4 12 a578
(B 4 13 a579
(B 4 14 a580
(B 4 15 a581
(X 4))))))))))))))

def T12 : Tr :=
(B 10 0 a21
(B 10 1 a22
(B 10 4 (B 11 0 a592
(B 11 1 a593
(B 11 2 a19
(B 11 4 a594
(B 11 5 a595
(B 11 6 a596
(B 11 7 a597
(B 11 8 a165
(B 11 9 a598
(B 11 10 a599
(B 11 12 (B 3 0 a388
(B 3 1 a600
(B 3 2 a25
(B 3 6 a601
(B 3 7 a391
(B 3 8 a28
(B 3 9 a393
(B 3 10 a602
(B 3 11 a31
(B 3 12 (B 14 0 a386
(B 14 1 a603
(B 14 2 a34
(B 14 3 a35
(B 14 4 a137
(B 14 5 a37
(B 14 7 a405
(B 14 8 a39
(B 14 9 a407
(B 14 10 a604
(B 14 11 a42
(B 14 13 a43
(B 14 15 (B 15 1 a331
(B 15 2 a45
(B 15 3 a46
(B 15 4 a138
(B 15 5 a48
(B 15 7 a49
(B 15 8 a50
(B 15 9 a51
(B 15 10 a605
(B 15 11 a135
(B 15 12 a54
(B 15 13 a413
(B 15 14 a56
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a57
(B 3 14 (B 5 0 a395
(B 5 1 a606
(B 5 2 a60
(B 5 3 a61
(B 5 4 a607
(B 5 7 a398
(B 5 8 a64
(B 5 9 a400
(B 5 10 a608
(B 5 11 a67
(B 5 12 a609
(B 5 13 a69
(B 5 15 a610
(X 5))))))))))))))
(B 3 15 a611
(X 3))))))))))))))
(B 11 14 a612
(B 11 15 a613
(X 11))))))))))))))
(B 10 5 a72
(B 10 6 a73
(B 10 7 a74
(B 10 8 a161
(B 10 9 a76
(B 10 11 a414
(B 10 12 a78
(B 10 13 a415
(B 10 14 a80
(B 10 15 a81
(X 10))))))))))))))

def T13 : Tr :=
(B 9 0 a220
(B 9 3 a5
(B 9 4 a477
(B 9 5 a222
(B 9 6 a478
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 (B 11 0 a627
(B 11 1 a628
(B 11 2 a467
(B 11 4 a594
(B 11 5 a629
(B 11 6 a630
(B 11 7 a631
(B 11 8 a632
(B 11 9 a633
(B 11 10 a634
(B 11 12 a635
(B 11 14 a636
(B 11 15 a637
(X 11))))))))))))))
(B 9 12 a251
(B 9 13 (B 10 0 a638
(B 10 1 (B 14 0 a482
(B 14 1 a342
(B 14 2 a483
(B 14 3 a484
(B 14 4 a485
(B 14 5 a486
(B 14 7 a487
(B 14 8 a488
(B 14 9 a489
(B 14 10 a639
(B 14 11 a491
(B 14 13 a492
(B 14 15 (B 15 1 a493
(B 15 2 a494
(B 15 3 a495
(B 15 4 a496
(B 15 5 a497
(B 15 7 a498
(B 15 8 a499
(B 15 9 a500
(B 15 10 a501
(B 15 11 a502
(B 15 12 a245
(B 15 13 a503
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 4 a640
(B 10 5 a641
(B 10 6 (B 14 0 a506
(B 14 1 a642
(B 14 2 a225
(B 14 3 a226
(B 14 4 a227
(B 14 5 a228
(B 14 7 a508
(B 14 8 a230
(B 14 9 a510
(B 14 10 a604
(B 14 11 a233
(B 14 13 a234
(B 14 15 (B 15 1 a643
(B 15 2 a236
(B 15 3 a237
(B 15 4 a238
(B 15 5 a239
(B 15 7 a240
(B 15 8 a241
(B 15 9 a242
(B 15 10 a605
(B 15 11 a244
(B 15 12 a245
(B 15 13 a246
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 10 7 a644
(B 10 8 a645
(B 10 9 a646
(B 10 11 a647
(B 10 12 a648
(B 10 13 a649
(B 10 14 a650
(B 10 15 a651
(X 10))))))))))))))
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))

def T14 : Tr :=
(B 1 0 a317
(B 1 3 a318
(B 1 4 (B 3 0 a82
(B 3 1 (B 9 0 a319
(B 9 3 a5
(B 9 4 a24
(B 9 5 a320
(B 9 6 a321
(B 9 7 a322
(B 9 8 a323
(B 9 10 a185
(B 9 11 a324
(B 9 12 a325
(B 9 13 a326
(B 9 14 a327
(B 9 15 a328
(X 9))))))))))))))
(B 3 2 a83
(B 3 6 a329
(B 3 7 a84
(B 3 8 a85
(B 3 9 a86
(B 3 10 a87
(B 3 11 a88
(B 3 12 (B 14 0 a89
(B 14 1 a330
(B 14 2 a90
(B 14 3 a91
(B 14 4 a137
(B 14 5 a93
(B 14 7 a94
(B 14 8 a95
(B 14 9 a96
(B 14 10 a97
(B 14 11 a98
(B 14 13 a99
(B 14 15 (B 15 1 a331
(B 15 2 a100
(B 15 3 a101
(B 15 4 a138
(B 15 5 a274
(B 15 7 a103
(B 15 8 a104
(B 15 9 a105
(B 15 10 a106
(B 15 11 a332
(B 15 12 a245
(B 15 13 a333
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 3 13 a107
(B 3 14 (B 5 0 a108
(B 5 1 a334
(B 5 2 a109
(B 5 3 a110
(B 5 4 a335
(B 5 7 a111
(B 5 8 a112
(B 5 9 a113
(B 5 10 a114
(B 5 11 a115
(B 5 12 a336
(B 5 13 a116
(B 5 15 a337
(X 5))))))))))))))
(B 3 15 a338
(X 3))))))))))))))
(B 1 5 a339
(B 1 6 (B 14 0 a340
(B 14 1 (B 9 0 a220
(B 9 3 a5
(B 9 4 a33
(B 9 5 a222
(B 9 6 a224
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 a341
(B 9 12 a251
(B 9 13 a342
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 14 2 a343
(B 14 3 a344
(B 14 4 a345
(B 14 5 a346
(B 14 7 a347
(B 14 8 a348
(B 14 9 a349
(B 14 10 a350
(B 14 11 a351
(B 14 13 a352
(B 14 15 (B 15 1 a267
(B 15 2 a353
(B 15 3 a354
(B 15 4 a355
(B 15 5 a356
(B 15 7 a357
(B 15 8 a358
(B 15 9 a359
(B 15 10 a360
(B 15 11 a361
(B 15 12 a245
(B 15 13 a362
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 1 7 a363
(B 1 8 a364
(B 1 9 a365
(B 1 11 T11
(B 1 12 a582
(B 1 13 (B 4 0 a583
(B 4 1 a584
(B 4 2 a3
(B 4 3 (B 13 0 a585
(B 13 1 a586
(B 13 2 a8
(B 13 5 a587
(B 13 6 a588
(B 13 7 a589
(B 13 8 a590
(B 13 9 a591
(B 13 10 T12
(B 13 11 a614
(B 13 12 a124
(B 13 14 a615
(B 13 15 a616
(X 13))))))))))))))
(B 4 7 a617
(B 4 8 a618
(B 4 9 a619
(B 4 10 (B 13 0 a620
(B 13 1 a621
(B 13 2 a470
(B 13 5 a622
(B 13 6 a623
(B 13 7 a624
(B 13 8 a625
(B 13 9 a626
(B 13 10 T13
(B 13 11 a652
(B 13 12 a653
(B 13 14 a654
(B 13 15 a655
(X 13))))))))))))))
(B 4 11 a656
(B 4 12 a657
(B 4 13 a658
(B 4 14 a659
(B 4 15 a660
(X 4))))))))))))))
(B 1 14 a661
(B 1 15 a662
(X 1))))))))))))))

def T15 : Tr :=
(B 4 0 a686
(B 4 1 a687
(B 4 2 a688
(B 4 3 a689
(B 4 7 a690
(B 4 8 a691
(B 4 9 a692
(B 4 10 a693
(B 4 11 a694
(B 4 12 (B 9 0 a220
(B 9 3 a695
(B 9 4 a221
(B 9 5 a696
(B 9 6 (B 15 1 a235
(B 15 2 a294
(B 15 3 a295
(B 15 4 a296
(B 15 5 a297
(B 15 7 (B 0 2 a697
(B 0 3 a698
(B 0 4 a699
(B 0 5 a700
(B 0 6 a701
(B 0 8 a702
(B 0 9 a703
(B 0 10 a704
(B 0 11 a705
(B 0 12 a706
(B 0 13 a707
(B 0 14 a708
(B 0 15 a709
(X 0))))))))))))))
(B 15 8 (B 7 0 a710
(B 7 2 a711
(B 7 3 a712
(B 7 4 a713
(B 7 5 a714
(B 7 6 a715
(B 7 9 a716
(B 7 10 a717
(B 7 11 a718
(B 7 12 a719
(B 7 13 a720
(B 7 14 a721
(B 7 15 a722
(X 7))))))))))))))
(B 15 9 a723
(B 15 10 a243
(B 15 11 a301
(B 15 12 a245
(B 15 13 a302
(B 15 14 a247
(X 15))))))))))))))
(B 9 7 a248
(B 9 8 a249
(B 9 10 a724
(B 9 11 a250
(B 9 12 a251
(B 9 13 a252
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 4 13 a725
(B 4 14 (B 15 1 a726
(B 15 2 a727
(B 15 3 a728
(B 15 4 a729
(B 15 5 a730
(B 15 7 a731
(B 15 8 a732
(B 15 9 a723
(B 15 10 a733
(B 15 11 a734
(B 15 12 a245
(B 15 13 a735
(B 15 14 a247
(X 15))))))))))))))
(B 4 15 (B 15 1 a726
(B 15 2 a271
(B 15 3 a728
(B 15 4 a273
(B 15 5 a730
(B 15 7 a275
(B 15 8 a276
(B 15 9 a723
(B 15 10 a733
(B 15 11 a278
(B 15 12 a245
(B 15 13 a279
(B 15 14 a247
(X 15))))))))))))))
(X 4))))))))))))))

def T16 : Tr :=
(B 4 0 a686
(B 4 1 a687
(B 4 2 a688
(B 4 3 a689
(B 4 7 a690
(B 4 8 a691
(B 4 9 a692
(B 4 10 a693
(B 4 11 a694
(B 4 12 (B 9 0 a220
(B 9 3 a5
(B 9 4 a221
(B 9 5 a222
(B 9 6 (B 15 1 a235
(B 15 2 a294
(B 15 3 a295
(B 15 4 a296
(B 15 5 a297
(B 15 7 (B 0 2 a737
(B 0 3 a738
(B 0 4 a699
(B 0 5 a739
(B 0 6 a701
(B 0 8 a702
(B 0 9 a703
(B 0 10 a740
(B 0 11 a705
(B 0 12 a706
(B 0 13 a707
(B 0 14 a708
(B 0 15 a709
(X 0))))))))))))))
(B 15 8 (B 7 0 a710
(B 7 2 a741
(B 7 3 a742
(B 7 4 a713
(B 7 5 a743
(B 7 6 a715
(B 7 9 a716
(B 7 10 a744
(B 7 11 a718
(B 7 12 a719
(B 7 13 a720
(B 7 14 a721
(B 7 15 a722
(X 7))))))))))))))
(B 15 9 a277
(B 15 10 a243
(B 15 11 a301
(B 15 12 a245
(B 15 13 a302
(B 15 14 a247
(X 15))))))))))))))
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 a250
(B 9 12 a251
(B 9 13 a252
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 4 13 a725
(B 4 14 (B 15 1 a267
(B 15 2 a727
(B 15 3 a272
(B 15 4 a729
(B 15 5 a274
(B 15 7 a731
(B 15 8 a732
(B 15 9 a277
(B 15 10 a268
(B 15 11 a734
(B 15 12 a245
(B 15 13 a735
(B 15 14 a247
(X 15))))))))))))))
(B 4 15 (B 15 1 a267
(B 15 2 a271
(B 15 3 a272
(B 15 4 a273
(B 15 5 a274
(B 15 7 a275
(B 15 8 a276
(B 15 9 a277
(B 15 10 a268
(B 15 11 a278
(B 15 12 a245
(B 15 13 a279
(B 15 14 a247
(X 15))))))))))))))
(X 4))))))))))))))

def T17 : Tr :=
(B 6 2 a0
(B 6 3 T6
(B 6 4 a280
(B 6 5 (B 3 0 a281
(B 3 1 a282
(B 3 2 a283
(B 3 6 (B 9 0 a220
(B 9 3 a5
(B 9 4 a26
(B 9 5 a222
(B 9 6 (B 14 0 a284
(B 14 1 a224
(B 14 2 a285
(B 14 3 a286
(B 14 4 a287
(B 14 5 a288
(B 14 7 a289
(B 14 8 a290
(B 14 9 a291
(B 14 10 a232
(B 14 11 a292
(B 14 13 a293
(B 14 15 (B 15 1 a235
(B 15 2 a294
(B 15 3 a295
(B 15 4 a296
(B 15 5 a297
(B 15 7 a298
(B 15 8 a299
(B 15 9 a300
(B 15 10 a243
(B 15 11 a301
(B 15 12 a245
(B 15 13 a302
(B 15 14 a247
(X 15))))))))))))))
(X 14))))))))))))))
(B 9 7 a248
(B 9 8 a249
(B 9 10 a185
(B 9 11 a303
(B 9 12 a251
(B 9 13 a304
(B 9 14 a253
(B 9 15 a254
(X 9))))))))))))))
(B 3 7 a305
(B 3 8 a306
(B 3 9 a307
(B 3 10 a308
(B 3 11 a309
(B 3 12 a310
(B 3 13 a311
(B 3 14 a312
(B 3 15 a313
(X 3))))))))))))))
(B 6 7 a314
(B 6 8 a315
(B 6 9 a316
(B 6 10 T14
(B 6 11 a663
(B 6 12 (B 5 0 a664
(B 5 1 a665
(B 5 2 a666
(B 5 3 a667
(B 5 4 a668
(B 5 7 a669
(B 5 8 a670
(B 5 9 a671
(B 5 10 a672
(B 5 11 a673
(B 5 12 (B 14 0 a674
(B 14 1 a675
(B 14 2 a676
(B 14 3 a677
(B 14 4 a678
(B 14 5 a679
(B 14 7 a680
(B 14 8 a681
(B 14 9 a682
(B 14 10 a683
(B 14 11 a684
(B 14 13 a685
(B 14 15 T15
(X 14))))))))))))))
(B 5 13 a736
(B 5 15 (B 14 0 a674
(B 14 1 a675
(B 14 2 a676
(B 14 3 a677
(B 14 4 a678
(B 14 5 a679
(B 14 7 a680
(B 14 8 a681
(B 14 9 a682
(B 14 10 a683
(B 14 11 a684
(B 14 13 a685
(B 14 15 T16
(X 14))))))))))))))
(X 5))))))))))))))
(B 6 13 a745
(B 6 14 (B 5 0 a746
(B 5 1 a747
(B 5 2 a748
(B 5 3 a749
(B 5 4 a750
(B 5 7 a751
(B 5 8 a752
(B 5 9 a753
(B 5 10 a754
(B 5 11 a755
(B 5 12 a756
(B 5 13 a757
(B 5 15 a758
(X 5))))))))))))))
(B 6 15 a759
(X 6))))))))))))))

def T0 : Tr :=
T17

theorem T0_ok : chk N0 16 2 12 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30038_aux

open PEqualNP.Outside.L_lib_30038_aux in
theorem PEqualNP.Outside.L_lib_30038 : (
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 13], [0, 15], [3, 4], [6, 12], [0, 6]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 16 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 16 2 12 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
