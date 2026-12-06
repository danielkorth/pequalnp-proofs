import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30193_aux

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

def N0 : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 14], [0, 1]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 7), (1, 2), (1, 3), (2, 3), (2, 10), (3, 4), (3, 5), (4, 5), (4, 11), (5, 6), (5, 12), (6, 0), (6, 13), (7, 1), (7, 8), (8, 2), (8, 9), (9, 1), (9, 2), (10, 3), (10, 4), (11, 5), (11, 6), (12, 0), (12, 6), (13, 0), (13, 14), (14, 0), (14, 1)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [3,5,12,1] 0 [11,6,0,7,8,2,10,4] 0
def a1 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9] 2
def a2 : Tr := Tr.leaf [3,5,12,0,7,8,9] 0 [11,6,13,14,1,2,10,4] 0
def a3 : Tr := Tr.leaf [3,5,12,2] 0 [11,6,0,7,8,9,4] 0
def a4 : Tr := Tr.leaf [3,5,12,0,7,8,9] 1 [11,6,13,14,1,2,10,4] 0
def a5 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9] 1
def a6 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9] 3
def a7 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9] 4
def a8 : Tr := Tr.leaf [3,5,12,2] 0 [11,6,0,7,8,9,10,4] 0
def a9 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9] 0
def a10 : Tr := Tr.leaf [3,5,12,0,7,8,9] 2 [11,6,13,14,1,2,10,4] 0
def a11 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9,13] 2
def a12 : Tr := Tr.leaf [3,4,5,12,2] 0 [11,6,0,7,8,9,14] 2
def a13 : Tr := Tr.leaf [3,5,12] 0 [11,6,0,1,2,10,4] 0
def a14 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1] 2
def a15 : Tr := Tr.leaf [3,5,12,0,7,8,2] 0 [11,6,13,14,1,4] 0
def a16 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10] 2
def a17 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10] 3
def a18 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10] 4
def a19 : Tr := Tr.leaf [3,4,0,7,8,2] 0 [11,5,6,13,14,1] 1
def a20 : Tr := Tr.leaf [3,4,1] 0 [11,5,6,0,7,8,2,10] 1
def a21 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1] 1
def a22 : Tr := Tr.leaf [3,4] 0 [11,5,6,0,1,2,10] 1
def a23 : Tr := Tr.leaf [3,4,6,13,14,1] 0 [11,5,12,0,7,8,2,10] 1
def a24 : Tr := Tr.leaf [3,4,7,8,2] 0 [11,5,6,0,1] 1
def a25 : Tr := Tr.leaf [3,4,8,2] 0 [11,5,6,0,1] 1
def a26 : Tr := Tr.leaf [3,4,9,1] 0 [11,5,6,0,7,8,2,10] 1
def a27 : Tr := Tr.leaf [3,4,10] 0 [11,5,6,0,1] 1
def a28 : Tr := Tr.leaf [3,4,12,0,7,8,2] 0 [11,5,6,13,14,1] 1
def a29 : Tr := Tr.leaf [3,4,13,14,1] 0 [11,5,6,0,7,8,2,10] 1
def a30 : Tr := Tr.leaf [3,4,14,1] 0 [11,5,6,0,7,8,2,10] 1
def a31 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10] 1
def a32 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10,7] 3
def a33 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10,8] 4
def a34 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10,9] 3
def a35 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10] 0
def a36 : Tr := Tr.leaf [3,4,1] 0 [11,5,6,0,7,8,2,10,12] 3
def a37 : Tr := Tr.leaf [3,4] 0 [11,5,6,0,1,2,10,12] 3
def a38 : Tr := Tr.leaf [3,4,6,13,14,1] 0 [11,5,12,0,7,8,2,10] 2
def a39 : Tr := Tr.leaf [3,4,9,1] 0 [11,5,6,0,7,8,2,10,12] 3
def a40 : Tr := Tr.leaf [3,4,13,14,1] 0 [11,5,6,0,7,8,2,10,12] 3
def a41 : Tr := Tr.leaf [3,4,14,1] 0 [11,5,6,0,7,8,2,10,12] 3
def a42 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10,13] 2
def a43 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,2,10,14] 2
def a44 : Tr := Tr.leaf [3,4,5,12,0,7,8,2] 0 [11,6,13,14,1] 1
def a45 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,7] 3
def a46 : Tr := Tr.leaf [3,4,5,12] 1 [11,6,0,1,8,9] 3
def a47 : Tr := Tr.leaf [3,4,5,12,0,7,8,2] 0 [11,6,13,14,1,9] 4
def a48 : Tr := Tr.leaf [3,5,12,0,7,8,2] 0 [11,6,13,14,1,10,4] 0
def a49 : Tr := Tr.leaf [3,4,5,12,0,7,8,2] 0 [11,6,13,14,1] 0
def a50 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1,12] 1
def a51 : Tr := Tr.leaf [3,5,1] 0 [11,6,0,7,8,2,10,4] 0
def a52 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,12] 2
def a53 : Tr := Tr.leaf [3,4,5] 0 [11,6,0,1,12] 2
def a54 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,12] 2
def a55 : Tr := Tr.leaf [3,4,5,7,8,2] 0 [11,6,0,1,12] 2
def a56 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1,12] 2
def a57 : Tr := Tr.leaf [3,4,5,9,2] 0 [11,6,0,1,12] 2
def a58 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,12] 2
def a59 : Tr := Tr.leaf [3,4,0,1,2] 0 [11,5] 0
def a60 : Tr := Tr.leaf [3,4,1,2] 0 [11,5] 0
def a61 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,12] 3
def a62 : Tr := Tr.leaf [3,4] 0 [11,5,6,0,1,12] 3
def a63 : Tr := Tr.leaf [3,4,6,0,1,2] 0 [11,5] 0
def a64 : Tr := Tr.leaf [3,4,7,1,2] 0 [11,5] 0
def a65 : Tr := Tr.leaf [3,4,8,2] 0 [11,5,6,0,1,12] 3
def a66 : Tr := Tr.leaf [3,4,9,1,2] 0 [11,5] 0
def a67 : Tr := Tr.leaf [3,4,10] 0 [11,5,6,0,1,12] 3
def a68 : Tr := Tr.leaf [3,4,12,0,1,2] 0 [11,5] 0
def a69 : Tr := Tr.leaf [3,4,13,0,1,2] 0 [11,5] 0
def a70 : Tr := Tr.leaf [3,4,14,0,1,2] 0 [11,5] 0
def a71 : Tr := Tr.leaf [3,5,13,14,1] 0 [11,6,0,7,8,2,10,4] 0
def a72 : Tr := Tr.leaf [3,5,14,1] 0 [11,6,0,7,8,2,10,4] 0
def a73 : Tr := Tr.leaf [3,4,5,12,0,7,8,2] 0 [11,6,13,14,1] 2
def a74 : Tr := Tr.leaf [3,4,5,12,0,7,8,2] 0 [11,6,13,14,1] 3
def a75 : Tr := Tr.leaf [3,5,12] 1 [11,6,0,1,2,10,4] 0
def a76 : Tr := Tr.leaf [3,5,12,7,1] 0 [11,6,0,2,10,4] 0
def a77 : Tr := Tr.leaf [3,5,12,0] 0 [11,6,13,14,1,2,10,4] 0
def a78 : Tr := Tr.leaf [3,5,12,7,1,2] 0 [11,6,0,4] 0
def a79 : Tr := Tr.leaf [3,5,12,0] 1 [11,6,13,14,1,2,10,4] 0
def a80 : Tr := Tr.leaf [3,4,5,12,7,1,2] 0 [11,6,0] 1
def a81 : Tr := Tr.leaf [3,5,12,7,1] 0 [11,6,0,8,2,10,4] 0
def a82 : Tr := Tr.leaf [3,5,12,7,1] 0 [11,6,0,9,2,10,4] 0
def a83 : Tr := Tr.leaf [3,5,12,7,1,2] 0 [11,6,0,10,4] 0
def a84 : Tr := Tr.leaf [3,4,5,12,7,1,2] 0 [11,6,0] 0
def a85 : Tr := Tr.leaf [3,5,12,0] 2 [11,6,13,14,1,2,10,4] 0
def a86 : Tr := Tr.leaf [3,4,5,12,7,1,2] 0 [11,6,0,13] 2
def a87 : Tr := Tr.leaf [3,4,5,12,7,1,2] 0 [11,6,0,14] 2
def a88 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7] 2
def a89 : Tr := Tr.leaf [3,5,12,8,9,1] 0 [11,6,0,7,2,10,4] 0
def a90 : Tr := Tr.leaf [3,5,12,0,7] 0 [11,6,13,14,1,2,10,4] 0
def a91 : Tr := Tr.leaf [3,5,12,8,2] 0 [11,6,0,7,4] 0
def a92 : Tr := Tr.leaf [3,5,12,0,7] 1 [11,6,13,14,1,2,10,4] 0
def a93 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7] 1
def a94 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9] 2
def a95 : Tr := Tr.leaf [3,5,12,8,2] 0 [11,6,0,7,9,4] 0
def a96 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9] 1
def a97 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9] 3
def a98 : Tr := Tr.leaf [3,5,12,0,7,8,9] 5 [11,6,13,14,1,2,10,4] 0
def a99 : Tr := Tr.leaf [3,5,12,8,2] 0 [11,6,0,7,9,10,4] 0
def a100 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9] 0
def a101 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9,13] 2
def a102 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,9,14] 2
def a103 : Tr := Tr.leaf [3,5,12,8,2] 0 [11,6,0,7,10,4] 0
def a104 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7] 0
def a105 : Tr := Tr.leaf [3,5,12,0,7] 2 [11,6,13,14,1,2,10,4] 0
def a106 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,13] 2
def a107 : Tr := Tr.leaf [3,4,5,12,8,2] 0 [11,6,0,7,14] 2
def a108 : Tr := Tr.leaf [3,5,12,9,1] 0 [11,6,0,7,8,2,10,4] 0
def a109 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8] 2
def a110 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1] 2
def a111 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9] 2
def a112 : Tr := Tr.leaf [3,5,12,10] 0 [11,6,0,7,8,9,4] 0
def a113 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9] 1
def a114 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9] 3
def a115 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9] 4
def a116 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,2] 2
def a117 : Tr := Tr.leaf [3,4,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2] 4
def a118 : Tr := Tr.leaf [3,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2,4] 0
def a119 : Tr := Tr.leaf [3,4,1] 0 [11,5,6,0,7,8,2] 1
def a120 : Tr := Tr.leaf [3,4] 0 [11,5,6,0,1,2] 1
def a121 : Tr := Tr.leaf [3,4,6,13,14,1] 0 [11,5,12,0,7,8,2] 1
def a122 : Tr := Tr.leaf [3,4,9,1] 0 [11,5,6,0,7,8,2] 1
def a123 : Tr := Tr.leaf [3,4,10] 0 [11,5,6,0,1,2] 1
def a124 : Tr := Tr.leaf [3,4,13,14,1] 0 [11,5,6,0,7,8,2] 1
def a125 : Tr := Tr.leaf [3,4,14,1] 0 [11,5,6,0,7,8,2] 1
def a126 : Tr := Tr.leaf [3,4,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2] 1
def a127 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,2,7] 3
def a128 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,2,8] 3
def a129 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,2,9] 3
def a130 : Tr := Tr.leaf [3,4,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2] 0
def a131 : Tr := Tr.leaf [3,4,1] 0 [11,5,6,0,7,8,2,12] 3
def a132 : Tr := Tr.leaf [3,4] 0 [11,5,6,0,1,2,12] 3
def a133 : Tr := Tr.leaf [3,4,6,13,14,1] 0 [11,5,12,0,7,8,2] 2
def a134 : Tr := Tr.leaf [3,4,9,1] 0 [11,5,6,0,7,8,2,12] 3
def a135 : Tr := Tr.leaf [3,4,10] 0 [11,5,6,0,1,2,12] 3
def a136 : Tr := Tr.leaf [3,4,13,14,1] 0 [11,5,6,0,7,8,2,12] 3
def a137 : Tr := Tr.leaf [3,4,14,1] 0 [11,5,6,0,7,8,2,12] 3
def a138 : Tr := Tr.leaf [3,4,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2] 2
def a139 : Tr := Tr.leaf [3,4,5,12,0,7,8,9,10] 0 [11,6,13,14,1,2] 3
def a140 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9] 0
def a141 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9,13] 2
def a142 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,9,14] 2
def a143 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,7] 3
def a144 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,8] 3
def a145 : Tr := Tr.leaf [3,4,8,1,2] 0 [11,5] 0
def a146 : Tr := Tr.leaf [3,5,12,0,7,8] 0 [11,6,13,14,1,2,10,4] 0
def a147 : Tr := Tr.leaf [3,5,12,10] 0 [11,6,0,7,8,4] 0
def a148 : Tr := Tr.leaf [3,5,12,0,7,8] 1 [11,6,13,14,1,2,10,4] 0
def a149 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8] 1
def a150 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8] 3
def a151 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2] 4
def a152 : Tr := Tr.leaf [3,5,12,0,7,8,10] 0 [11,6,13,14,1,2,4] 0
def a153 : Tr := Tr.leaf [3,4,0,7,8,10] 0 [11,5,6,13,14,1,2] 1
def a154 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1] 3
def a155 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1] 2
def a156 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,7] 4
def a157 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,8,9] 4
def a158 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,9] 4
def a159 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1] 0
def a160 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,13] 3
def a161 : Tr := Tr.leaf [3,4,2] 0 [11,5,6,0,1,14] 3
def a162 : Tr := Tr.leaf [3,4,7,8,10] 0 [11,5,6,0,1,2] 1
def a163 : Tr := Tr.leaf [3,4,8,10] 0 [11,5,6,0,1,2] 1
def a164 : Tr := Tr.leaf [3,4,12,0,7,8,10] 0 [11,5,6,13,14,1,2] 1
def a165 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2] 1
def a166 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,1,2,8] 4
def a167 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2,9] 4
def a168 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2] 0
def a169 : Tr := Tr.leaf [3,4,5,0,7,8,10] 0 [11,6,13,14,1,2,12] 1
def a170 : Tr := Tr.leaf [3,4,5,1] 0 [11,6,0,7,8,2,12] 2
def a171 : Tr := Tr.leaf [3,5,2] 0 [11,6,0,7,8,10,4] 0
def a172 : Tr := Tr.leaf [3,4,5] 0 [11,6,0,1,2,12] 2
def a173 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,2,12] 2
def a174 : Tr := Tr.leaf [3,4,5,7,8,10] 0 [11,6,0,1,2,12] 2
def a175 : Tr := Tr.leaf [3,4,5,8,10] 0 [11,6,0,1,2,12] 2
def a176 : Tr := Tr.leaf [3,4,5,9,1] 0 [11,6,0,7,8,2,12] 2
def a177 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,2,12] 2
def a178 : Tr := Tr.leaf [3,4,2] 0 [11,5] 0
def a179 : Tr := Tr.leaf [3,4,8,2] 0 [11,5] 0
def a180 : Tr := Tr.leaf [3,4,5,13,14,1] 0 [11,6,0,7,8,2,12] 2
def a181 : Tr := Tr.leaf [3,4,5,14,1] 0 [11,6,0,7,8,2,12] 2
def a182 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2] 2
def a183 : Tr := Tr.leaf [3,4,5,12,0,7,8,10] 0 [11,6,13,14,1,2] 3
def a184 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8] 0
def a185 : Tr := Tr.leaf [3,5,12,0,7,8] 2 [11,6,13,14,1,2,10,4] 0
def a186 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,13] 2
def a187 : Tr := Tr.leaf [3,4,5,12,10] 0 [11,6,0,7,8,14] 2
def a188 : Tr := Tr.leaf [3,0,1,2] 0 [11,5,12] 0
def a189 : Tr := Tr.leaf [3,1,2] 0 [11,5,12] 0
def a190 : Tr := Tr.leaf [3,2] 0 [11,5,12] 0
def a191 : Tr := Tr.leaf [3,6,0,1,2] 0 [11,5,12] 0
def a192 : Tr := Tr.leaf [3,7,1,2] 0 [11,5,12] 0
def a193 : Tr := Tr.leaf [3,8,2] 0 [11,5,12] 0
def a194 : Tr := Tr.leaf [3,9,1,2] 0 [11,5,12] 0
def a195 : Tr := Tr.leaf [3,10] 0 [11,5,12] 0
def a196 : Tr := Tr.leaf [3,4,0,1,2] 0 [11,5,12] 0
def a197 : Tr := Tr.leaf [3,4,1,2] 0 [11,5,12] 0
def a198 : Tr := Tr.leaf [3,4,2] 0 [11,5,12] 0
def a199 : Tr := Tr.leaf [3,4] 0 [11,5,12] 0
def a200 : Tr := Tr.leaf [3,4,6,0,1,2] 0 [11,5,12] 0
def a201 : Tr := Tr.leaf [3,4,7,1,2] 0 [11,5,12] 0
def a202 : Tr := Tr.leaf [3,4,8,2] 0 [11,5,12] 0
def a203 : Tr := Tr.leaf [3,4,9,1,2] 0 [11,5,12] 0
def a204 : Tr := Tr.leaf [3,4,10] 0 [11,5,12] 0
def a205 : Tr := Tr.leaf [3,5,0,1] 0 [11,6,13,14,2,10,4] 0
def a206 : Tr := Tr.leaf [3,4,12,6,13,14] 0 [11,5,0,1] 2
def a207 : Tr := Tr.leaf [3,5,0,7,8,2] 0 [11,6,13,14,1,4] 0
def a208 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1] 1
def a209 : Tr := Tr.leaf [3,4,12,6,13,14] 0 [11,5,0,1,7] 3
def a210 : Tr := Tr.leaf [3,4,12,6,13,14] 0 [11,5,0,1,8,9] 3
def a211 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1,9] 4
def a212 : Tr := Tr.leaf [3,5,0,7,8,2] 0 [11,6,13,14,1,10,4] 0
def a213 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1] 0
def a214 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1] 2
def a215 : Tr := Tr.leaf [3,4,5,0,7,8,2] 0 [11,6,13,14,1] 3
def a216 : Tr := Tr.leaf [3,5,0,1,2] 0 [11,6,13,14,4] 0
def a217 : Tr := Tr.leaf [3,4,12,0,1,2] 0 [11,5,6,13,14] 1
def a218 : Tr := Tr.leaf [3,4,5,0,1,2] 0 [11,6,13,14] 1
def a219 : Tr := Tr.leaf [3,5,0,1] 0 [11,6,13,14,7,8,2,10,4] 0
def a220 : Tr := Tr.leaf [3,5,0,1] 0 [11,6,13,14,8,2,10,4] 0
def a221 : Tr := Tr.leaf [3,5,0,1] 0 [11,6,13,14,9,2,10,4] 0
def a222 : Tr := Tr.leaf [3,5,0,1,2] 0 [11,6,13,14,10,4] 0
def a223 : Tr := Tr.leaf [3,4,5,0,1,2] 0 [11,6,13,14] 0
def a224 : Tr := Tr.leaf [3,4,5,0,1,2] 0 [11,6,13,14,12] 1
def a225 : Tr := Tr.leaf [3,4,5,0,1,2] 0 [11,6,13,14] 2
def a226 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1] 2
def a227 : Tr := Tr.leaf [3,5,2] 0 [11,6,0,1,4] 0
def a228 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1] 1
def a229 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,7] 3
def a230 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,8,9] 3
def a231 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,9] 3
def a232 : Tr := Tr.leaf [3,5,2] 0 [11,6,0,1,10,4] 0
def a233 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1] 0
def a234 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,13] 2
def a235 : Tr := Tr.leaf [3,4,5,2] 0 [11,6,0,1,14] 2
def a236 : Tr := Tr.leaf [3,5] 0 [11,6,0,1,2,10,4] 0
def a237 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1] 2
def a238 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1] 1
def a239 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,7] 3
def a240 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,8,9] 3
def a241 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,9] 3
def a242 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1] 0
def a243 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,13] 2
def a244 : Tr := Tr.leaf [3,4,5] 1 [11,6,0,1,14] 2
def a245 : Tr := Tr.leaf [3,5,7,1] 0 [11,6,0,2,10,4] 0
def a246 : Tr := Tr.leaf [3,5,7,1,2] 0 [11,6,0,4] 0
def a247 : Tr := Tr.leaf [3,4,5,7,1,2] 0 [11,6,0] 1
def a248 : Tr := Tr.leaf [3,5,7,1] 0 [11,6,0,8,2,10,4] 0
def a249 : Tr := Tr.leaf [3,5,7,1] 0 [11,6,0,9,2,10,4] 0
def a250 : Tr := Tr.leaf [3,5,7,1,2] 0 [11,6,0,10,4] 0
def a251 : Tr := Tr.leaf [3,4,5,7,1,2] 0 [11,6,0] 0
def a252 : Tr := Tr.leaf [3,4,5,7,1,2] 0 [11,6,0,12] 2
def a253 : Tr := Tr.leaf [3,4,5,7,1,2] 0 [11,6,0,13] 2
def a254 : Tr := Tr.leaf [3,4,5,7,1,2] 0 [11,6,0,14] 2
def a255 : Tr := Tr.leaf [3,5,8,9,1] 0 [11,6,13,14,2,10,4] 0
def a256 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1] 2
def a257 : Tr := Tr.leaf [3,5,8,2] 0 [11,6,0,1,4] 0
def a258 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1] 1
def a259 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1,7] 3
def a260 : Tr := Tr.leaf [3,4,12,6,13,14] 0 [11,5,8,9,1] 2
def a261 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1,9] 3
def a262 : Tr := Tr.leaf [3,5,8,2] 0 [11,6,0,1,10,4] 0
def a263 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1] 0
def a264 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1,13] 2
def a265 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,0,1,14] 2
def a266 : Tr := Tr.leaf [3,5,8,2] 0 [11,6,13,14,4] 0
def a267 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,13,14] 1
def a268 : Tr := Tr.leaf [3,5,12,0,1] 0 [11,6,13,14,7,8,2,10,4] 0
def a269 : Tr := Tr.leaf [3,5,12,0,1] 0 [11,6,13,14,8,2,10,4] 0
def a270 : Tr := Tr.leaf [3,5,12,0,1] 0 [11,6,13,14,9,2,10,4] 0
def a271 : Tr := Tr.leaf [3,5,8,2] 0 [11,6,13,14,10,4] 0
def a272 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,13,14] 0
def a273 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,13,14,12] 1
def a274 : Tr := Tr.leaf [3,4,5,8,2] 0 [11,6,13,14] 2
def a275 : Tr := Tr.leaf [3,5,9,1] 0 [11,6,0,7,8,2,10,4] 0
def a276 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1] 2
def a277 : Tr := Tr.leaf [3,5,10] 0 [11,6,0,1,4] 0
def a278 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1] 1
def a279 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,7] 3
def a280 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,8,9] 3
def a281 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,9] 3
def a282 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1] 0
def a283 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,13] 2
def a284 : Tr := Tr.leaf [3,4,5,10] 0 [11,6,0,1,14] 2
def a285 : Tr := Tr.leaf [3,4,13,0,1,2] 0 [11,5,12] 0
def a286 : Tr := Tr.leaf [3,4,14,0,1,2] 0 [11,5,12] 0
def a287 : Tr := Tr.leaf [3,12,6,13,14,1] 0 [11,5,0,7,8,2,10,4] 1
def a288 : Tr := Tr.leaf [3,12,0,1] 0 [11,5,2,10,4] 1
def a289 : Tr := Tr.leaf [3,12,0,1,2] 0 [11,5,4] 1
def a290 : Tr := Tr.leaf [3,12,0,1] 0 [11,5,7,8,2,10,4] 1
def a291 : Tr := Tr.leaf [3,12,0,1] 0 [11,5,8,2,10,4] 1
def a292 : Tr := Tr.leaf [3,12,0,1,2] 0 [11,5,10,4] 1
def a293 : Tr := Tr.leaf [3,12,0,1,2] 0 [11,5] 0
def a294 : Tr := Tr.leaf [3,13,0,1,2] 0 [11,5,12] 0
def a295 : Tr := Tr.leaf [3,14,0,1,2] 0 [11,5,12] 0
def a296 : Tr := Tr.leaf [3,5,12,13,14,1] 0 [11,6,0,7,8,2,10,4] 0
def a297 : Tr := Tr.leaf [3,5,12,14,1] 0 [11,6,0,7,8,2,10,4] 0

def T1 : Tr :=
(B 1 0 a110
(B 1 4 a15
(B 1 5 (B 9 0 a111
(B 9 3 a2
(B 9 4 a112
(B 9 5 a4
(B 9 6 a113
(B 9 7 a114
(B 9 8 a115
(B 9 10 (B 2 0 a116
(B 2 1 a117
(B 2 4 a118
(B 2 5 (B 4 0 a19
(B 4 1 a119
(B 4 2 a21
(B 4 3 a120
(B 4 6 a121
(B 4 7 a24
(B 4 8 a25
(B 4 9 a122
(B 4 10 a123
(B 4 12 a28
(B 4 13 a124
(B 4 14 a125
(X 4)))))))))))))
(B 2 6 a126
(B 2 7 a127
(B 2 8 a128
(B 2 9 a129
(B 2 11 a130
(B 2 12 (B 4 0 a19
(B 4 1 a131
(B 4 2 a21
(B 4 3 a132
(B 4 6 a133
(B 4 7 a24
(B 4 8 a25
(B 4 9 a134
(B 4 10 a135
(B 4 12 a28
(B 4 13 a136
(B 4 14 a137
(X 4)))))))))))))
(B 2 13 a138
(B 2 14 a139
(X 2)))))))))))))
(B 9 11 a140
(B 9 12 a10
(B 9 13 a141
(B 9 14 a142
(X 9)))))))))))))
(B 1 6 a44
(B 1 7 a143
(B 1 8 a144
(B 1 9 a47
(B 1 10 a48
(B 1 11 a49
(B 1 12 (B 5 0 a50
(B 5 1 a51
(B 5 2 a52
(B 5 3 a53
(B 5 4 a54
(B 5 7 a55
(B 5 8 a56
(B 5 9 a57
(B 5 10 a58
(B 5 11 (B 4 0 a59
(B 4 1 a60
(B 4 2 a61
(B 4 3 a62
(B 4 6 a63
(B 4 7 a64
(B 4 8 a145
(B 4 9 a66
(B 4 10 a67
(B 4 12 a68
(B 4 13 a69
(B 4 14 a70
(X 4)))))))))))))
(B 5 13 a71
(B 5 14 a72
(X 5)))))))))))))
(B 1 13 a73
(B 1 14 a74
(X 1)))))))))))))

def T2 : Tr :=
(B 5 0 (B 14 2 a205
(B 14 3 (B 1 0 a206
(B 1 4 a207
(B 1 5 a28
(B 1 6 a208
(B 1 7 a209
(B 1 8 a210
(B 1 9 a211
(B 1 10 a212
(B 1 11 a213
(B 1 12 a50
(B 1 13 a214
(B 1 14 a215
(X 1)))))))))))))
(B 14 4 a216
(B 14 5 a217
(B 14 6 a218
(B 14 7 a219
(B 14 8 a220
(B 14 9 a221
(B 14 10 a222
(B 14 11 a223
(B 14 12 a224
(B 14 13 a225
(X 14)))))))))))))
(B 5 1 a51
(B 5 2 (B 1 0 a226
(B 1 4 a227
(B 1 5 a28
(B 1 6 a228
(B 1 7 a229
(B 1 8 a230
(B 1 9 a231
(B 1 10 a232
(B 1 11 a233
(B 1 12 a52
(B 1 13 a234
(B 1 14 a235
(X 1)))))))))))))
(B 5 3 a236
(B 5 4 (B 1 0 a237
(B 1 4 a15
(B 1 5 a28
(B 1 6 a238
(B 1 7 a239
(B 1 8 a240
(B 1 9 a241
(B 1 10 a48
(B 1 11 a242
(B 1 12 a54
(B 1 13 a243
(B 1 14 a244
(X 1)))))))))))))
(B 5 7 (B 0 2 a245
(B 0 3 a77
(B 0 4 a246
(B 0 5 a79
(B 0 6 a247
(B 0 8 a248
(B 0 9 a249
(B 0 10 a250
(B 0 11 a251
(B 0 12 a252
(B 0 13 a253
(B 0 14 a254
(X 0)))))))))))))
(B 5 8 (B 14 2 a255
(B 14 3 (B 1 0 a256
(B 1 4 a257
(B 1 5 a28
(B 1 6 a258
(B 1 7 a259
(B 1 8 a260
(B 1 9 a261
(B 1 10 a262
(B 1 11 a263
(B 1 12 a56
(B 1 13 a264
(B 1 14 a265
(X 1)))))))))))))
(B 14 4 a266
(B 14 5 a217
(B 14 6 a267
(B 14 7 a268
(B 14 8 a269
(B 14 9 a270
(B 14 10 a271
(B 14 11 a272
(B 14 12 a273
(B 14 13 a274
(X 14)))))))))))))
(B 5 9 a275
(B 5 10 (B 1 0 a276
(B 1 4 a277
(B 1 5 a28
(B 1 6 a278
(B 1 7 a279
(B 1 8 a280
(B 1 9 a281
(B 1 10 a48
(B 1 11 a282
(B 1 12 a58
(B 1 13 a283
(B 1 14 a284
(X 1)))))))))))))
(B 5 11 a68
(B 5 13 a71
(B 5 14 a72
(X 5)))))))))))))

def T3 : Tr :=
(B 12 1 a0
(B 12 2 (B 9 0 a1
(B 9 3 a2
(B 9 4 a3
(B 9 5 a4
(B 9 6 a5
(B 9 7 a6
(B 9 8 a7
(B 9 10 a8
(B 9 11 a9
(B 9 12 a10
(B 9 13 a11
(B 9 14 a12
(X 9)))))))))))))
(B 12 3 a13
(B 12 4 (B 1 0 a14
(B 1 4 a15
(B 1 5 (B 10 0 a16
(B 10 1 a17
(B 10 2 a18
(B 10 5 (B 4 0 a19
(B 4 1 a20
(B 4 2 a21
(B 4 3 a22
(B 4 6 a23
(B 4 7 a24
(B 4 8 a25
(B 4 9 a26
(B 4 10 a27
(B 4 12 a28
(B 4 13 a29
(B 4 14 a30
(X 4)))))))))))))
(B 10 6 a31
(B 10 7 a32
(B 10 8 a33
(B 10 9 a34
(B 10 11 a35
(B 10 12 (B 4 0 a19
(B 4 1 a36
(B 4 2 a21
(B 4 3 a37
(B 4 6 a38
(B 4 7 a24
(B 4 8 a25
(B 4 9 a39
(B 4 10 a27
(B 4 12 a28
(B 4 13 a40
(B 4 14 a41
(X 4)))))))))))))
(B 10 13 a42
(B 10 14 a43
(X 10)))))))))))))
(B 1 6 a44
(B 1 7 a45
(B 1 8 a46
(B 1 9 a47
(B 1 10 a48
(B 1 11 a49
(B 1 12 (B 5 0 a50
(B 5 1 a51
(B 5 2 a52
(B 5 3 a53
(B 5 4 a54
(B 5 7 a55
(B 5 8 a56
(B 5 9 a57
(B 5 10 a58
(B 5 11 (B 4 0 a59
(B 4 1 a60
(B 4 2 a61
(B 4 3 a62
(B 4 6 a63
(B 4 7 a64
(B 4 8 a65
(B 4 9 a66
(B 4 10 a67
(B 4 12 a68
(B 4 13 a69
(B 4 14 a70
(X 4)))))))))))))
(B 5 13 a71
(B 5 14 a72
(X 5)))))))))))))
(B 1 13 a73
(B 1 14 a74
(X 1)))))))))))))
(B 12 5 a75
(B 12 7 (B 0 2 a76
(B 0 3 a77
(B 0 4 a78
(B 0 5 a79
(B 0 6 a80
(B 0 8 a81
(B 0 9 a82
(B 0 10 a83
(B 0 11 a84
(B 0 12 a85
(B 0 13 a86
(B 0 14 a87
(X 0)))))))))))))
(B 12 8 (B 7 0 a88
(B 7 2 a89
(B 7 3 a90
(B 7 4 a91
(B 7 5 a92
(B 7 6 a93
(B 7 9 (B 9 0 a94
(B 9 3 a2
(B 9 4 a95
(B 9 5 a4
(B 9 6 a96
(B 9 7 a97
(B 9 8 a98
(B 9 10 a99
(B 9 11 a100
(B 9 12 a10
(B 9 13 a101
(B 9 14 a102
(X 9)))))))))))))
(B 7 10 a103
(B 7 11 a104
(B 7 12 a105
(B 7 13 a106
(B 7 14 a107
(X 7)))))))))))))
(B 12 9 a108
(B 12 10 (B 8 0 a109
(B 8 1 T1
(B 8 3 a146
(B 8 4 a147
(B 8 5 a148
(B 8 6 a149
(B 8 7 a150
(B 8 10 (B 2 0 a116
(B 2 1 a151
(B 2 4 a152
(B 2 5 (B 4 0 a153
(B 4 1 a119
(B 4 2 (B 1 0 a154
(B 1 4 a15
(B 1 5 a21
(B 1 6 a155
(B 1 7 a156
(B 1 8 a157
(B 1 9 a158
(B 1 10 a48
(B 1 11 a159
(B 1 12 a61
(B 1 13 a160
(B 1 14 a161
(X 1)))))))))))))
(B 4 3 a120
(B 4 6 a121
(B 4 7 a162
(B 4 8 a163
(B 4 9 a122
(B 4 10 a123
(B 4 12 a164
(B 4 13 a124
(B 4 14 a125
(X 4)))))))))))))
(B 2 6 a165
(B 2 7 a127
(B 2 8 a166
(B 2 9 a167
(B 2 11 a168
(B 2 12 (B 5 0 a169
(B 5 1 a170
(B 5 2 a171
(B 5 3 a172
(B 5 4 a173
(B 5 7 a174
(B 5 8 a175
(B 5 9 a176
(B 5 10 a177
(B 5 11 (B 4 0 a59
(B 4 1 a60
(B 4 2 a178
(B 4 3 a132
(B 4 6 a63
(B 4 7 a64
(B 4 8 a179
(B 4 9 a66
(B 4 10 a135
(B 4 12 a68
(B 4 13 a69
(B 4 14 a70
(X 4)))))))))))))
(B 5 13 a180
(B 5 14 a181
(X 5)))))))))))))
(B 2 13 a182
(B 2 14 a183
(X 2)))))))))))))
(B 8 11 a184
(B 8 12 a185
(B 8 13 a186
(B 8 14 a187
(X 8)))))))))))))
(B 12 11 (B 3 0 a188
(B 3 1 a189
(B 3 2 a190
(B 3 6 a191
(B 3 7 a192
(B 3 8 a193
(B 3 9 a194
(B 3 10 a195
(B 3 11 (B 4 0 a196
(B 4 1 a197
(B 4 2 a198
(B 4 3 a199
(B 4 6 a200
(B 4 7 a201
(B 4 8 a202
(B 4 9 a203
(B 4 10 a204
(B 4 12 T2
(B 4 13 a285
(B 4 14 a286
(X 4)))))))))))))
(B 3 12 (B 5 0 a287
(B 5 1 a51
(B 5 2 a288
(B 5 3 a236
(B 5 4 a289
(B 5 7 a290
(B 5 8 a291
(B 5 9 a275
(B 5 10 a292
(B 5 11 a293
(B 5 13 a71
(B 5 14 a72
(X 5)))))))))))))
(B 3 13 a294
(B 3 14 a295
(X 3)))))))))))))
(B 12 13 a296
(B 12 14 a297
(X 12)))))))))))))

def T0 : Tr :=
T3

theorem T0_ok : chk N0 15 3 11 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30193_aux

open PEqualNP.Outside.L_lib_30193_aux in
theorem PEqualNP.Outside.L_lib_30193 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 14], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 15 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 15 3 11 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
