import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30184_aux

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

def N0 : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 7), (1, 2), (1, 9), (2, 3), (2, 4), (3, 4), (3, 11), (4, 5), (4, 12), (5, 6), (5, 13), (6, 0), (6, 1), (7, 1), (7, 8), (8, 1), (8, 2), (9, 2), (9, 10), (10, 2), (10, 3), (11, 4), (11, 5), (12, 5), (12, 6), (13, 6), (13, 14), (14, 0), (14, 6)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,8,0] 0
def a1 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,8,3,11,5,13,14,0] 0
def a2 : Tr := Tr.leaf [6,1,9,10,3,4,5] 0 [7,8,2,0] 0
def a3 : Tr := Tr.leaf [6,1,2] 1 [7,8,4,5,13,14,0] 0
def a4 : Tr := Tr.leaf [6,1,9,10,3,4,12] 0 [7,8,2,5,13,14,0] 0
def a5 : Tr := Tr.leaf [6,1,2] 0 [7,8,4,5,13,14,0] 0
def a6 : Tr := Tr.leaf [6,0,1,9,10,3,4,5] 0 [7,8,2] 0
def a7 : Tr := Tr.leaf [6,0,1,9,10,3,4,5] 0 [7,8,2] 1
def a8 : Tr := Tr.leaf [6,1,2,9] 2 [7,8,4,5,13,14,0] 0
def a9 : Tr := Tr.leaf [6,1,2,10] 2 [7,8,4,5,13,14,0] 0
def a10 : Tr := Tr.leaf [6,1,9,10,3,4,12] 0 [7,8,2,11,5,13,14,0] 0
def a11 : Tr := Tr.leaf [6,1,2,12] 0 [7,8,4,5,13,14,0] 0
def a12 : Tr := Tr.leaf [6,1,9,10,3,4,5] 0 [7,8,2,13,14,0] 0
def a13 : Tr := Tr.leaf [6,1,9,10,3,4,5] 0 [7,8,2,14,0] 0
def a14 : Tr := Tr.leaf [6,1,2,3,4,12] 0 [7,8,5,13,14,0] 0
def a15 : Tr := Tr.leaf [6,2,4,12] 0 [7,1,9,10,3,11,5,13,14,0] 1
def a16 : Tr := Tr.leaf [6,3,4,5] 0 [7,1,2] 1
def a17 : Tr := Tr.leaf [6,4,5] 0 [7,1,2] 1
def a18 : Tr := Tr.leaf [6,5] 0 [7,1,2] 1
def a19 : Tr := Tr.leaf [6,1,2] 1 [7,0] 0
def a20 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13,14] 1
def a21 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14] 1
def a22 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13,14] 4
def a23 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14] 2
def a24 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14] 3
def a25 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14] 0
def a26 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14,8] 1
def a27 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13,14] 2
def a28 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13,14] 3
def a29 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13,14] 5
def a30 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14,12] 3
def a31 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,2,4,5,13,14] 4
def a32 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11] 1
def a33 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,2,3,11] 1
def a34 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,2,3,11] 1
def a35 : Tr := Tr.leaf [6,0,1,9,10,4,5] 0 [7,2,3,11] 1
def a36 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,2,3,11] 1
def a37 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,2,3,11] 1
def a38 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1,9,10] 0
def a39 : Tr := Tr.leaf [6,0,1,9,10,8] 2 [7,2,3,11] 1
def a40 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,2,3,11] 1
def a41 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,0] 1
def a42 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3] 1
def a43 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,2,3] 1
def a44 : Tr := Tr.leaf [6,1,9,10,11,4,12] 0 [7,2,3,5,13,14,0] 1
def a45 : Tr := Tr.leaf [6,1,9,10,3] 0 [7,2,4,5,13,14,0] 1
def a46 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,2,3] 0
def a47 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,2,3,8] 1
def a48 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3] 2
def a49 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3] 3
def a50 : Tr := Tr.leaf [6,1,9,10,3,12] 0 [7,2,4,5,13,14,0] 1
def a51 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,13,14,0] 1
def a52 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,14,0] 1
def a53 : Tr := Tr.leaf [6,0,1,9,10,12,5] 0 [7,2,3,11] 1
def a54 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,2,3,11] 1
def a55 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,2,3,11] 1
def a56 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11] 4
def a57 : Tr := Tr.leaf [6,1,9,10,3,11] 0 [7,2,4,5,13,14,0] 1
def a58 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11] 0
def a59 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11,8] 1
def a60 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11] 2
def a61 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,10,3,11] 3
def a62 : Tr := Tr.leaf [6,1,9,10,3,11,12] 0 [7,2,4,5,13,14,0] 1
def a63 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,2,4,5,0] 1
def a64 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5] 1
def a65 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5] 1
def a66 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5] 4
def a67 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5] 2
def a68 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5] 0
def a69 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5,8] 1
def a70 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5] 2
def a71 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5] 3
def a72 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5] 5
def a73 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5,12] 3
def a74 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,2,4,5,14,0] 1
def a75 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,2,4,5,13,0] 1
def a76 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13] 1
def a77 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13] 1
def a78 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13] 4
def a79 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13] 2
def a80 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13] 3
def a81 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13] 0
def a82 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13,8] 1
def a83 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13] 2
def a84 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13] 3
def a85 : Tr := Tr.leaf [6,0,2,4,12] 0 [7,1,9,10,3,11,5,13] 5
def a86 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,2,4,5,13,12] 3
def a87 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,2] 1
def a88 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2] 1
def a89 : Tr := Tr.leaf [6,0,5] 0 [7,1,2] 1
def a90 : Tr := Tr.leaf [6,0] 0 [7,1,2] 1
def a91 : Tr := Tr.leaf [6,0,8] 0 [7,1,2] 1
def a92 : Tr := Tr.leaf [6,0,9,10,3,4,5] 0 [7,1,2] 1
def a93 : Tr := Tr.leaf [6,0,10,3,4,5] 0 [7,1,2] 1
def a94 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,2] 1
def a95 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2] 1
def a96 : Tr := Tr.leaf [6,0,13] 0 [7,1,2] 1
def a97 : Tr := Tr.leaf [6,0,14] 1 [7,1,2] 1
def a98 : Tr := Tr.leaf [6,1,2] 1 [7,3,4,5,13,14,0] 0
def a99 : Tr := Tr.leaf [6,1,2] 1 [7,4,5,13,14,0] 0
def a100 : Tr := Tr.leaf [6,1,2] 1 [7,5,13,14,0] 0
def a101 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 2
def a102 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 3
def a103 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 4
def a104 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 0
def a105 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 1
def a106 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14,12] 4
def a107 : Tr := Tr.leaf [6,0,1,9,10,3,11] 1 [7,8,2,4,5,13,14] 5
def a108 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,8,2,3,11] 2
def a109 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,8,2,3,11] 2
def a110 : Tr := Tr.leaf [6,0,1,9,10,4,5] 0 [7,8,2,3,11] 2
def a111 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,8,2,3,11] 2
def a112 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,8,2,3,11] 2
def a113 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1,9,10,8] 1
def a114 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,8,2,3,11] 2
def a115 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,0] 2
def a116 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,8,2,3] 2
def a117 : Tr := Tr.leaf [6,1,9,10,11,4,12] 0 [7,8,2,3,5,13,14,0] 2
def a118 : Tr := Tr.leaf [6,1,9,10,3] 0 [7,8,2,4,5,13,14,0] 2
def a119 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,8,2,3] 0
def a120 : Tr := Tr.leaf [6,0,1,9,10,11,4,5] 0 [7,8,2,3] 1
def a121 : Tr := Tr.leaf [6,1,9,10,3,12] 0 [7,8,2,4,5,13,14,0] 2
def a122 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,13,14,0] 2
def a123 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,14,0] 2
def a124 : Tr := Tr.leaf [6,0,1,9,10,12,5] 0 [7,8,2,3,11] 2
def a125 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,8,2,3,11] 2
def a126 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,8,2,3,11] 2
def a127 : Tr := Tr.leaf [6,1,9,10,3,11] 0 [7,8,2,4,5,13,14,0] 2
def a128 : Tr := Tr.leaf [6,1,9,10,3,11,12] 0 [7,8,2,4,5,13,14,0] 2
def a129 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,8,2,4,5,0] 2
def a130 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5] 2
def a131 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5] 3
def a132 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5] 0
def a133 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5] 1
def a134 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5,12] 4
def a135 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,8,2,4,5,14,0] 2
def a136 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,8,2,4,5,13,0] 2
def a137 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13] 2
def a138 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13] 3
def a139 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13] 4
def a140 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13] 0
def a141 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13] 1
def a142 : Tr := Tr.leaf [6,0,1,9,10,3,11,14] 1 [7,8,2,4,5,13,12] 4
def a143 : Tr := Tr.leaf [6,1,2] 1 [7,9,10,3,4,5,13,14,0] 0
def a144 : Tr := Tr.leaf [6,1,2] 1 [7,10,3,4,5,13,14,0] 0
def a145 : Tr := Tr.leaf [6,1,2] 1 [7,11,4,5,13,14,0] 0
def a146 : Tr := Tr.leaf [6,1,2] 1 [7,12,5,13,14,0] 0
def a147 : Tr := Tr.leaf [6,1,2] 1 [7,13,14,0] 0
def a148 : Tr := Tr.leaf [6,1,2] 1 [7,14,0] 0
def a149 : Tr := Tr.leaf [6,8,2,4,12] 0 [7,1,9,10,3,11,5,13,14,0] 1
def a150 : Tr := Tr.leaf [6,9,10,3,4,5] 0 [7,1,2] 1
def a151 : Tr := Tr.leaf [6,10,3,4,5] 0 [7,1,2] 1
def a152 : Tr := Tr.leaf [6,11,4,5] 0 [7,1,2] 1
def a153 : Tr := Tr.leaf [6,12,5] 0 [7,1,2] 1
def a154 : Tr := Tr.leaf [6,13] 0 [7,1,2] 1
def a155 : Tr := Tr.leaf [6,14] 0 [7,1,2] 1
def a156 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,0] 0
def a157 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,2,4,12,0] 0
def a158 : Tr := Tr.leaf [6,0,2] 0 [7,1,9,10,3,4,12] 1
def a159 : Tr := Tr.leaf [6,0,3,11,5] 0 [7,1,2,4,12] 1
def a160 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 1
def a161 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 2
def a162 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 3
def a163 : Tr := Tr.leaf [6,0,1,9,10,3,11] 2 [7,2,4,5,13,14] 2
def a164 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11] 2
def a165 : Tr := Tr.leaf [6,0,1,9,10,3,11] 5 [7,2,4,5,13,14] 2
def a166 : Tr := Tr.leaf [6,0,1,9,10,3,11] 0 [7,2,4,5,13,14] 2
def a167 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11] 0
def a168 : Tr := Tr.leaf [6,0,1,9,10,3,11,8] 2 [7,2,4,5,13,14] 2
def a169 : Tr := Tr.leaf [6,0,1,9,10,3,11] 3 [7,2,4,5,13,14] 2
def a170 : Tr := Tr.leaf [6,0,1,9,10,3,11] 4 [7,2,4,5,13,14] 2
def a171 : Tr := Tr.leaf [6,0,1,9,10,3,11,12] 2 [7,2,4,5,13,14] 2
def a172 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,2,4,5,0] 2
def a173 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5] 1
def a174 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5] 3
def a175 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,9] 2
def a176 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,10] 2
def a177 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5] 4
def a178 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5,14] 2
def a179 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,2,4,5,13,0] 2
def a180 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13] 1
def a181 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13] 3
def a182 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,9] 2
def a183 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,10] 2
def a184 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13] 4
def a185 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 5
def a186 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 0
def a187 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14,8] 1
def a188 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14,9] 2
def a189 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14,10] 2
def a190 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 4
def a191 : Tr := Tr.leaf [6,0,1,9,10,3,11] 2 [7,2,4,5,13,14,12] 3
def a192 : Tr := Tr.leaf [6,0,1,9,10,3,11] 5 [7,2,4,5,13,14,12] 3
def a193 : Tr := Tr.leaf [6,0,1,9,10,3,11] 0 [7,2,4,5,13,14,12] 3
def a194 : Tr := Tr.leaf [6,0,1,9,10,3,11,8] 2 [7,2,4,5,13,14,12] 3
def a195 : Tr := Tr.leaf [6,0,1,9,10,3,11] 3 [7,2,4,5,13,14,12] 3
def a196 : Tr := Tr.leaf [6,0,1,9,10,3,11] 4 [7,2,4,5,13,14,12] 3
def a197 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11,12] 1
def a198 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11,13,14,12] 1
def a199 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11,14,12] 1
def a200 : Tr := Tr.leaf [6,0,4,12] 0 [7,1,2,3,11,5,13,14] 6
def a201 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3,4,12] 1
def a202 : Tr := Tr.leaf [6,0] 0 [7,1,2,3,4,12] 1
def a203 : Tr := Tr.leaf [6,0,8,2] 0 [7,1,9,10,3,4,12] 1
def a204 : Tr := Tr.leaf [6,0,9,10,3,11,5] 0 [7,1,2,4,12] 1
def a205 : Tr := Tr.leaf [6,0,10,3,11,5] 0 [7,1,2,4,12] 1
def a206 : Tr := Tr.leaf [6,0,11,5] 0 [7,1,2,3,4,12] 1
def a207 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 1
def a208 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 2
def a209 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 3
def a210 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 4
def a211 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 5
def a212 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 0
def a213 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14,8] 1
def a214 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14,9] 2
def a215 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14,10] 2
def a216 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14,11] 4
def a217 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,3,11] 2
def a218 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,3,11] 0
def a219 : Tr := Tr.leaf [6,1,9,10,3,11,12] 1 [7,2,4,5,13,14,0] 0
def a220 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,2,4,5,0] 0
def a221 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5] 1
def a222 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5] 3
def a223 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,9] 2
def a224 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,10] 2
def a225 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,11] 4
def a226 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,2,4,5,14,12] 3
def a227 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,2,4,5,13,0] 0
def a228 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13] 1
def a229 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13] 3
def a230 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,9] 2
def a231 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,10] 2
def a232 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,11] 4
def a233 : Tr := Tr.leaf [6,0,12] 0 [7,1,2,3,4,5,13,14] 6
def a234 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3,4,12] 1
def a235 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3,4,12] 1
def a236 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,2,4,12] 1
def a237 : Tr := Tr.leaf [6,0,1,9] 1 [7,2,3,4,12] 2
def a238 : Tr := Tr.leaf [6,0,1,9] 2 [7,2,3,4,12] 2
def a239 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,2,3,4,12] 2
def a240 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,2,3,4,12] 2
def a241 : Tr := Tr.leaf [6,1,9,10,4,12] 0 [7,2,3,11,5,13,14,0] 0
def a242 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,2,3,4,12] 2
def a243 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,2,3,4,12] 2
def a244 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,9,10] 0
def a245 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,9,10] 0
def a246 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3,4,12] 3
def a247 : Tr := Tr.leaf [6,0] 0 [7,1,2,3,4,12] 3
def a248 : Tr := Tr.leaf [6,0,8,2,3,4,5] 0 [7,1,9,10] 0
def a249 : Tr := Tr.leaf [6,0,1] 1 [7,2,3,4,12] 2
def a250 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,3,4,12] 2
def a251 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,4,12,3] 2
def a252 : Tr := Tr.leaf [6,0,1,5] 0 [7,2,3,4,12] 2
def a253 : Tr := Tr.leaf [6,0,1] 0 [7,2,3,4,12] 2
def a254 : Tr := Tr.leaf [6,0,9,2,3,4,5] 0 [7,1] 0
def a255 : Tr := Tr.leaf [6,0,1,8] 2 [7,2,3,4,12] 2
def a256 : Tr := Tr.leaf [6,0,9,2,3,4,5] 0 [7,1,10] 0
def a257 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,2,3,4,12] 2
def a258 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,12,3,4] 2
def a259 : Tr := Tr.leaf [6,0,1,13] 0 [7,2,3,4,12] 2
def a260 : Tr := Tr.leaf [6,0,1,14] 1 [7,2,3,4,12] 2
def a261 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,3,4,12] 3
def a262 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,9,10] 0
def a263 : Tr := Tr.leaf [6,0,12,3,4,5] 0 [7,1,9,10] 0
def a264 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3,4,12] 3
def a265 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3,4,12] 3
def a266 : Tr := Tr.leaf [6,0,1,9,10,8] 2 [7,2,3,4,12] 2
def a267 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,2,3,4,12] 2
def a268 : Tr := Tr.leaf [6,0,1,9,10,11,5] 0 [7,2,3,4,12] 2
def a269 : Tr := Tr.leaf [6,1,9,10,12] 0 [7,2,3,4,5,13,14,0] 0
def a270 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,2,3,4,12] 2
def a271 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,2,3,4,12] 2
def a272 : Tr := Tr.leaf [6,1,9,4,12] 0 [7,2,3,11,5,13,14,0] 0
def a273 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,2,3,4,12] 2
def a274 : Tr := Tr.leaf [6,0,1,9] 0 [7,2,3,4,12] 2
def a275 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1,9] 0
def a276 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,9] 0
def a277 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,9] 0
def a278 : Tr := Tr.leaf [6,0,8,2,3,4,5] 0 [7,1,9] 0
def a279 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,10,3,4,12] 3
def a280 : Tr := Tr.leaf [6,0,10,2,3,4,5] 0 [7,1,9] 0
def a281 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,9] 0
def a282 : Tr := Tr.leaf [6,0,12,3,4,5] 0 [7,1,9] 0
def a283 : Tr := Tr.leaf [6,0,1,9,8] 2 [7,2,3,4,12] 2
def a284 : Tr := Tr.leaf [6,0,1,9,11,5] 0 [7,2,3,4,12] 2
def a285 : Tr := Tr.leaf [6,1,9,12] 0 [7,2,3,4,5,13,14,0] 0
def a286 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,2,3,4,12] 2
def a287 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,2,3,4,12] 2
def a288 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,2,4,12] 2
def a289 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,2,4,12] 0
def a290 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,2,4,12,8] 1
def a291 : Tr := Tr.leaf [6,0,1] 1 [7,2,3,4,12,9] 1
def a292 : Tr := Tr.leaf [6,0,1,3,11,5] 0 [7,2,4,12,9] 1
def a293 : Tr := Tr.leaf [6,1,4,12] 0 [7,2,3,11,5,13,14,0] 0
def a294 : Tr := Tr.leaf [6,0,1,5] 0 [7,2,3,4,12,9] 1
def a295 : Tr := Tr.leaf [6,0,1] 0 [7,2,3,4,12,9] 1
def a296 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1] 0
def a297 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1] 0
def a298 : Tr := Tr.leaf [6,0,4,5] 0 [7,1] 0
def a299 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3,4,12,9] 2
def a300 : Tr := Tr.leaf [6,0] 0 [7,1,2,3,4,12,9] 2
def a301 : Tr := Tr.leaf [6,0,8,2,3,4,5] 0 [7,1] 0
def a302 : Tr := Tr.leaf [6,0,10,2,3,4,5] 0 [7,1] 0
def a303 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1] 0
def a304 : Tr := Tr.leaf [6,0,12,5] 0 [7,1] 0
def a305 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3,4,12,9] 2
def a306 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3,4,12,9] 2
def a307 : Tr := Tr.leaf [6,0,1,8] 2 [7,2,3,4,12,9] 1
def a308 : Tr := Tr.leaf [6,0,1,10,3,11,5] 0 [7,2,4,12,9] 1
def a309 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,2,3,4,12,9] 1
def a310 : Tr := Tr.leaf [6,1,12] 0 [7,2,3,4,5,13,14,0] 0
def a311 : Tr := Tr.leaf [6,0,1,13] 0 [7,2,3,4,12,9] 1
def a312 : Tr := Tr.leaf [6,0,1,14] 1 [7,2,3,4,12,9] 1
def a313 : Tr := Tr.leaf [6,0,1,9] 1 [7,2,3,4,12,10] 1
def a314 : Tr := Tr.leaf [6,0,1,9] 2 [7,2,3,4,12,10] 1
def a315 : Tr := Tr.leaf [6,0,1,9,3,11,5] 0 [7,2,4,12,10] 1
def a316 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,2,3,4,12,10] 1
def a317 : Tr := Tr.leaf [6,0,1,9] 0 [7,2,3,4,12,10] 1
def a318 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3,4,12,10] 2
def a319 : Tr := Tr.leaf [6,0] 0 [7,1,2,3,4,12,10] 2
def a320 : Tr := Tr.leaf [6,0,1] 1 [7,2,3,4,12,10] 1
def a321 : Tr := Tr.leaf [6,0,1,3,11,5] 0 [7,2,4,12,10] 1
def a322 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,4,12,10,3] 2
def a323 : Tr := Tr.leaf [6,0,1,5] 0 [7,2,3,4,12,10] 1
def a324 : Tr := Tr.leaf [6,0,1] 0 [7,2,3,4,12,10] 1
def a325 : Tr := Tr.leaf [6,0,1,8] 2 [7,2,3,4,12,10] 1
def a326 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,10,3,4,12] 2
def a327 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,2,3,4,12,10] 1
def a328 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,12,10,3,4] 2
def a329 : Tr := Tr.leaf [6,0,1,13] 0 [7,2,3,4,12,10] 1
def a330 : Tr := Tr.leaf [6,0,1,14] 1 [7,2,3,4,12,10] 1
def a331 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,9] 0
def a332 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3,4,12,10] 2
def a333 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3,4,12,10] 2
def a334 : Tr := Tr.leaf [6,0,1,9,8] 2 [7,2,3,4,12,10] 1
def a335 : Tr := Tr.leaf [6,0,1,9,11,5] 0 [7,2,3,4,12,10] 1
def a336 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,2,3,4,12,10] 1
def a337 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,2,3,4,12,10] 1
def a338 : Tr := Tr.leaf [6,0,1,9,10,3] 1 [7,2,4,12,11] 2
def a339 : Tr := Tr.leaf [6,0,1,9,10,3] 2 [7,2,4,12,11] 2
def a340 : Tr := Tr.leaf [6,0,1,9] 1 [7,2,3] 1
def a341 : Tr := Tr.leaf [6,0,1,9] 2 [7,2,3] 1
def a342 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,2,3] 1
def a343 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,2,3] 1
def a344 : Tr := Tr.leaf [6,0,1,9,10,4,5] 0 [7,2,3] 1
def a345 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,2,3] 1
def a346 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,2,3] 1
def a347 : Tr := Tr.leaf [6,0,2,3] 2 [7,1,9,10] 0
def a348 : Tr := Tr.leaf [6,0,3,2] 2 [7,1,9,10] 0
def a349 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3] 2
def a350 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3] 2
def a351 : Tr := Tr.leaf [6,0] 0 [7,1,2,3] 2
def a352 : Tr := Tr.leaf [6,0,8,2,3] 3 [7,1,9,10] 0
def a353 : Tr := Tr.leaf [6,0,1] 1 [7,2,3] 1
def a354 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,3,4,12,11] 3
def a355 : Tr := Tr.leaf [6,0,1,4,5] 0 [7,2,3] 1
def a356 : Tr := Tr.leaf [6,0,1,5] 0 [7,2,3] 1
def a357 : Tr := Tr.leaf [6,0,1] 0 [7,2,3] 1
def a358 : Tr := Tr.leaf [6,0,9,2,3] 3 [7,1] 0
def a359 : Tr := Tr.leaf [6,0,1,8] 2 [7,2,3] 1
def a360 : Tr := Tr.leaf [6,0,9,2,3] 3 [7,1,10] 0
def a361 : Tr := Tr.leaf [6,0,1,11,4,5] 0 [7,2,3] 1
def a362 : Tr := Tr.leaf [6,0,1,12,5] 0 [7,2,3] 1
def a363 : Tr := Tr.leaf [6,0,1,13] 0 [7,2,3] 1
def a364 : Tr := Tr.leaf [6,0,1,14] 1 [7,2,3] 1
def a365 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,3,4,12,11] 4
def a366 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,2,3] 2
def a367 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,3] 2
def a368 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3] 2
def a369 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3] 2
def a370 : Tr := Tr.leaf [6,0,1,9,10,8] 2 [7,2,3] 1
def a371 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,2,3] 1
def a372 : Tr := Tr.leaf [6,0,1,9,10,12,5] 0 [7,2,3] 1
def a373 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,2,3] 1
def a374 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,2,3] 1
def a375 : Tr := Tr.leaf [6,0,1,9,4,5] 0 [7,2,3] 1
def a376 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,2,3] 1
def a377 : Tr := Tr.leaf [6,0,1,9] 0 [7,2,3] 1
def a378 : Tr := Tr.leaf [6,0,2,3] 2 [7,1,9] 0
def a379 : Tr := Tr.leaf [6,0,3,2] 2 [7,1,9] 0
def a380 : Tr := Tr.leaf [6,0,8,2,3] 3 [7,1,9] 0
def a381 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,10,3,4,12,11] 4
def a382 : Tr := Tr.leaf [6,0,10,2,3] 3 [7,1,9] 0
def a383 : Tr := Tr.leaf [6,0,1,9,8] 2 [7,2,3] 1
def a384 : Tr := Tr.leaf [6,0,1,9,11,4,5] 0 [7,2,3] 1
def a385 : Tr := Tr.leaf [6,0,1,9,12,5] 0 [7,2,3] 1
def a386 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,2,3] 1
def a387 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,2,3] 1
def a388 : Tr := Tr.leaf [6,0,1,9,10,3,5] 0 [7,2,4,12,11] 2
def a389 : Tr := Tr.leaf [6,0,1,9,10,3] 0 [7,2,4,12,11] 2
def a390 : Tr := Tr.leaf [6,0,1,9] 1 [7,2,3,4,12,11] 3
def a391 : Tr := Tr.leaf [6,0,1,9] 2 [7,2,3,4,12,11] 3
def a392 : Tr := Tr.leaf [6,0,2,4,5] 0 [7,1,9,3] 0
def a393 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,2,3,4,12,11] 3
def a394 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,2,3,4,12,11] 3
def a395 : Tr := Tr.leaf [6,0,1,9,10,4,5] 0 [7,2,3] 0
def a396 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,2,3,4,12,11] 3
def a397 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,2,3,4,12,11] 3
def a398 : Tr := Tr.leaf [6,0,1,9,10,8] 2 [7,2,3,4,12,11] 3
def a399 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,2,3,4,12,11] 3
def a400 : Tr := Tr.leaf [6,0,1,9,10,12,5] 0 [7,2,3] 0
def a401 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,2,3,4,12,11] 3
def a402 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,2,3,4,12,11] 3
def a403 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3] 0
def a404 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,3,4,12,11] 4
def a405 : Tr := Tr.leaf [6,0] 0 [7,1,2,3,4,12,11] 4
def a406 : Tr := Tr.leaf [6,0,8,2,4,5] 0 [7,1,9,3] 0
def a407 : Tr := Tr.leaf [6,0,1] 1 [7,2,3,4,12,11] 3
def a408 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,3] 0
def a409 : Tr := Tr.leaf [6,0,1,4,5] 0 [7,2,3] 0
def a410 : Tr := Tr.leaf [6,0,1,5] 0 [7,2,3,4,12,11] 3
def a411 : Tr := Tr.leaf [6,0,1] 0 [7,2,3,4,12,11] 3
def a412 : Tr := Tr.leaf [6,0,1,8] 2 [7,2,3,4,12,11] 3
def a413 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3] 0
def a414 : Tr := Tr.leaf [6,0,1,11,4,5] 0 [7,2,3] 0
def a415 : Tr := Tr.leaf [6,0,1,12,5] 0 [7,2,3] 0
def a416 : Tr := Tr.leaf [6,0,1,13] 0 [7,2,3,4,12,11] 3
def a417 : Tr := Tr.leaf [6,0,1,14] 1 [7,2,3,4,12,11] 3
def a418 : Tr := Tr.leaf [6,0,10,2,4,5] 0 [7,1,9,3] 0
def a419 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,2,3] 0
def a420 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,3] 0
def a421 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,3,4,12,11] 4
def a422 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,3,4,12,11] 4
def a423 : Tr := Tr.leaf [6,0,1,9,4,5] 0 [7,2,3] 0
def a424 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,2,3,4,12,11] 3
def a425 : Tr := Tr.leaf [6,0,1,9] 0 [7,2,3,4,12,11] 3
def a426 : Tr := Tr.leaf [6,0,1,9,8] 2 [7,2,3,4,12,11] 3
def a427 : Tr := Tr.leaf [6,0,1,9,11,4,5] 0 [7,2,3] 0
def a428 : Tr := Tr.leaf [6,0,1,9,12,5] 0 [7,2,3] 0
def a429 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,2,3,4,12,11] 3
def a430 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,2,3,4,12,11] 3
def a431 : Tr := Tr.leaf [6,0,1,9,10,3,8] 2 [7,2,4,12,11] 2
def a432 : Tr := Tr.leaf [6,0,1,9,10,3] 3 [7,2,4,12,11] 2
def a433 : Tr := Tr.leaf [6,0,1,9,10,3] 4 [7,2,4,12,11] 2
def a434 : Tr := Tr.leaf [6,1,9,10,3,12] 0 [7,2,4,5,13,14,0] 0
def a435 : Tr := Tr.leaf [6,0,1,9,10,3,13] 0 [7,2,4,12,11] 2
def a436 : Tr := Tr.leaf [6,0,1,9,10,3,14] 1 [7,2,4,12,11] 2
def a437 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,2,4,12,13,14,0] 0
def a438 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,2,4,12,14,0] 0
def a439 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,3,11,5,13,14,0] 0
def a440 : Tr := Tr.leaf [6,1,2] 0 [7,4,5,13,14,0] 0
def a441 : Tr := Tr.leaf [6,1,2,3,4,12] 0 [7,5,13,14,0] 0
def a442 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,12,0] 0
def a443 : Tr := Tr.leaf [6,0,1,9,10,3,11] 2 [7,8,2,4,5,13,14] 3
def a444 : Tr := Tr.leaf [6,0,1,9,10,3,11] 5 [7,8,2,4,5,13,14] 3
def a445 : Tr := Tr.leaf [6,0,1,9,10,3,11] 0 [7,8,2,4,5,13,14] 3
def a446 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,3,11,8] 1
def a447 : Tr := Tr.leaf [6,0,1,9,10,3,11] 3 [7,8,2,4,5,13,14] 3
def a448 : Tr := Tr.leaf [6,0,1,9,10,3,11] 4 [7,8,2,4,5,13,14] 3
def a449 : Tr := Tr.leaf [6,0,1,9,10,3,11,12] 2 [7,8,2,4,5,13,14] 3
def a450 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,8,2,4,5,0] 3
def a451 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5,14] 3
def a452 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,8,2,4,5,13,0] 3
def a453 : Tr := Tr.leaf [6,0,1,9,10,3,11] 2 [7,8,2,4,5,13,14,12] 4
def a454 : Tr := Tr.leaf [6,0,1,9,10,3,11] 5 [7,8,2,4,5,13,14,12] 4
def a455 : Tr := Tr.leaf [6,0,1,9,10,3,11] 0 [7,8,2,4,5,13,14,12] 4
def a456 : Tr := Tr.leaf [6,0,1,9,10,3,11] 3 [7,8,2,4,5,13,14,12] 4
def a457 : Tr := Tr.leaf [6,0,1,9,10,3,11] 4 [7,8,2,4,5,13,14,12] 4
def a458 : Tr := Tr.leaf [6,3,11,5] 0 [7,1,2,4,12] 1
def a459 : Tr := Tr.leaf [6,4,12] 0 [7,1,2,3,11,5,13,14,0] 1
def a460 : Tr := Tr.leaf [6,5] 0 [7,1,2,3,4,12] 1
def a461 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,3,11,8] 1
def a462 : Tr := Tr.leaf [6,1,9,10,3,11,12] 1 [7,8,2,4,5,13,14,0] 0
def a463 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,8,2,4,5,0] 0
def a464 : Tr := Tr.leaf [6,0,1,9,10,3,11,13] 0 [7,8,2,4,5,14,12] 4
def a465 : Tr := Tr.leaf [6,1,9,10,3,11,14] 0 [7,8,2,4,5,13,0] 0
def a466 : Tr := Tr.leaf [6,9,10,3,11,5] 0 [7,1,2,4,12] 1
def a467 : Tr := Tr.leaf [6,10,3,11,5] 0 [7,1,2,4,12] 1
def a468 : Tr := Tr.leaf [6,11,5] 0 [7,1,2,3,4,12] 1
def a469 : Tr := Tr.leaf [6,12] 0 [7,1,2,3,4,5,13,14,0] 1
def a470 : Tr := Tr.leaf [6,13] 0 [7,1,2,3,4,12] 1
def a471 : Tr := Tr.leaf [6,14] 0 [7,1,2,3,4,12] 1
def a472 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4,12] 2
def a473 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,8,2,3,4,12] 3
def a474 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,8,2,3,4,12] 3
def a475 : Tr := Tr.leaf [6,1,9,10,4,12] 0 [7,8,2,3,11,5,13,14,0] 0
def a476 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,8,2,3,4,12] 3
def a477 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,8,2,3,4,12] 3
def a478 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,3,4,12] 3
def a479 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,3,4,12] 3
def a480 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,3,4,12] 3
def a481 : Tr := Tr.leaf [6,0,9,2,3,4,5] 0 [7,1,8] 1
def a482 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,8,2,3,4,12] 3
def a483 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,3,4,12] 3
def a484 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,3,4,12] 3
def a485 : Tr := Tr.leaf [6,0,1,9] 1 [7,8,2,3,4,12] 3
def a486 : Tr := Tr.leaf [6,0,1,9] 2 [7,8,2,3,4,12] 3
def a487 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,4,12,3] 3
def a488 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,8,2,3,4,12] 3
def a489 : Tr := Tr.leaf [6,0,1,9] 0 [7,8,2,3,4,12] 3
def a490 : Tr := Tr.leaf [6,0,10,2,3,4,5] 0 [7,1,9,8] 1
def a491 : Tr := Tr.leaf [6,0,1,9,11,5] 0 [7,8,2,3,4,12] 3
def a492 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,12,3,4] 3
def a493 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,8,2,3,4,12] 3
def a494 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,8,2,3,4,12] 3
def a495 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,9,10,8] 1
def a496 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,9,10,8] 1
def a497 : Tr := Tr.leaf [6,0,8,2] 0 [7,1,9,10,3,4,12] 4
def a498 : Tr := Tr.leaf [6,0,9,10,8] 0 [7,1,2,3,4,12] 3
def a499 : Tr := Tr.leaf [6,0,10,8] 0 [7,1,2,3,4,12] 3
def a500 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,9,10,8] 1
def a501 : Tr := Tr.leaf [6,0,12,3,4,5] 0 [7,1,9,10,8] 1
def a502 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,8,2,3,4,12] 3
def a503 : Tr := Tr.leaf [6,0,1,9,10,11,5] 0 [7,8,2,3,4,12] 3
def a504 : Tr := Tr.leaf [6,1,9,10,12] 0 [7,8,2,3,4,5,13,14,0] 0
def a505 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,8,2,3,4,12] 3
def a506 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,8,2,3,4,12] 3
def a507 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4,12] 3
def a508 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4,12] 0
def a509 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4,12] 1
def a510 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,3,4,12,9] 2
def a511 : Tr := Tr.leaf [6,0,1,3,11,5] 0 [7,8,2,4,12,9] 2
def a512 : Tr := Tr.leaf [6,1,4,12] 0 [7,8,2,3,11,5,13,14,0] 0
def a513 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,3,4,12,9] 2
def a514 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,3,4,12,9] 2
def a515 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1,8] 1
def a516 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,8] 1
def a517 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,8] 1
def a518 : Tr := Tr.leaf [6,0,8,2] 0 [7,1,9,10,3,4,12] 2
def a519 : Tr := Tr.leaf [6,0,10,2,3,4,5] 0 [7,1,8] 1
def a520 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,8] 1
def a521 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,8] 1
def a522 : Tr := Tr.leaf [6,0,1,10,3,11,5] 0 [7,8,2,4,12,9] 2
def a523 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,8,2,3,4,12,9] 2
def a524 : Tr := Tr.leaf [6,1,12] 0 [7,8,2,3,4,5,13,14,0] 0
def a525 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,3,4,12,9] 2
def a526 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,3,4,12,9] 2
def a527 : Tr := Tr.leaf [6,0,1,9] 1 [7,8,2,3,4,12,10] 2
def a528 : Tr := Tr.leaf [6,0,1,9] 2 [7,8,2,3,4,12,10] 2
def a529 : Tr := Tr.leaf [6,0,1,9,3,11,5] 0 [7,8,2,4,12,10] 2
def a530 : Tr := Tr.leaf [6,1,9,4,12] 0 [7,8,2,3,11,5,13,14,0] 0
def a531 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,8,2,3,4,12,10] 2
def a532 : Tr := Tr.leaf [6,0,1,9] 0 [7,8,2,3,4,12,10] 2
def a533 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,3,4,12,10] 2
def a534 : Tr := Tr.leaf [6,0,1,3,11,5] 0 [7,8,2,4,12,10] 2
def a535 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,3,4,12,10] 2
def a536 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,3,4,12,10] 2
def a537 : Tr := Tr.leaf [6,0,1,11,5] 0 [7,8,2,3,4,12,10] 2
def a538 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,3,4,12,10] 2
def a539 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,3,4,12,10] 2
def a540 : Tr := Tr.leaf [6,0,2,3,4,5] 0 [7,1,9,8] 1
def a541 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,9,8] 1
def a542 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,9,8] 1
def a543 : Tr := Tr.leaf [6,0,8,2] 0 [7,1,9,10,3,4,12] 3
def a544 : Tr := Tr.leaf [6,0,9,8] 0 [7,1,2,3,4,12,10] 2
def a545 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,9,8] 1
def a546 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,9,8] 1
def a547 : Tr := Tr.leaf [6,0,1,9,11,5] 0 [7,8,2,3,4,12,10] 2
def a548 : Tr := Tr.leaf [6,1,9,12] 0 [7,8,2,3,4,5,13,14,0] 0
def a549 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,8,2,3,4,12,10] 2
def a550 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,8,2,3,4,12,10] 2
def a551 : Tr := Tr.leaf [6,0,1,9,10] 1 [7,8,2,3,4,12,11] 4
def a552 : Tr := Tr.leaf [6,0,1,9,10] 2 [7,8,2,3,4,12,11] 4
def a553 : Tr := Tr.leaf [6,0,1,9,10,5] 0 [7,8,2,3,4,12,11] 4
def a554 : Tr := Tr.leaf [6,0,1,9,10] 0 [7,8,2,3,4,12,11] 4
def a555 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,3,4,12,11] 4
def a556 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,4,12,11] 2
def a557 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,3,4,12,11] 4
def a558 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,3,4,12,11] 4
def a559 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,11,4,12] 2
def a560 : Tr := Tr.leaf [6,0,9,2] 0 [7,1,12,11,4] 2
def a561 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,3,4,12,11] 4
def a562 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,3,4,12,11] 4
def a563 : Tr := Tr.leaf [6,0,1,9] 1 [7,8,2,3,4,12,11] 4
def a564 : Tr := Tr.leaf [6,0,1,9] 2 [7,8,2,3,4,12,11] 4
def a565 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,4,12,11] 3
def a566 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,8,2,3,4,12,11] 4
def a567 : Tr := Tr.leaf [6,0,1,9] 0 [7,8,2,3,4,12,11] 4
def a568 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,11,4,12] 3
def a569 : Tr := Tr.leaf [6,0,10,2] 0 [7,1,9,12,11,4] 3
def a570 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,8,2,3,4,12,11] 4
def a571 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,8,2,3,4,12,11] 4
def a572 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,9,10] 0
def a573 : Tr := Tr.leaf [6,0,8,2] 0 [7,1,9,10,3,4,12,11] 5
def a574 : Tr := Tr.leaf [6,0,9,10,8] 0 [7,1,2,3,4,12,11] 4
def a575 : Tr := Tr.leaf [6,0,10,8] 0 [7,1,2,3,4,12,11] 4
def a576 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,9,10,8] 1
def a577 : Tr := Tr.leaf [6,0,1,9,10] 3 [7,8,2,3,4,12,11] 4
def a578 : Tr := Tr.leaf [6,0,1,9,10,3] 1 [7,8,2,4,12,11] 3
def a579 : Tr := Tr.leaf [6,0,1,9,10,3] 2 [7,8,2,4,12,11] 3
def a580 : Tr := Tr.leaf [6,0,1,9,10,3,5] 0 [7,8,2,4,12,11] 3
def a581 : Tr := Tr.leaf [6,0,1,9,10,3] 0 [7,8,2,4,12,11] 3
def a582 : Tr := Tr.leaf [6,0,1,9,10,3] 3 [7,8,2,4,12,11] 3
def a583 : Tr := Tr.leaf [6,0,1,9,10,3] 4 [7,8,2,4,12,11] 3
def a584 : Tr := Tr.leaf [6,1,9,10,3,12] 0 [7,8,2,4,5,13,14,0] 0
def a585 : Tr := Tr.leaf [6,0,1,9,10,3,13] 0 [7,8,2,4,12,11] 3
def a586 : Tr := Tr.leaf [6,0,1,9,10,3,14] 1 [7,8,2,4,12,11] 3
def a587 : Tr := Tr.leaf [6,0,1,9,10,13] 0 [7,8,2,3,4,12,11] 4
def a588 : Tr := Tr.leaf [6,0,1,9,10,14] 1 [7,8,2,3,4,12,11] 4
def a589 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,12,13,14,0] 0
def a590 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,12,14,0] 0
def a591 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,9,10,3,11,5,13,14,0] 0
def a592 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,10,3,11,5,13,14,0] 0
def a593 : Tr := Tr.leaf [6,1,2,3,4,12] 0 [7,11,5,13,14,0] 0
def a594 : Tr := Tr.leaf [6,1,2] 0 [7,12,5,13,14,0] 0
def a595 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,13,14,0] 0
def a596 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,14,0] 0
def a597 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,9] 2
def a598 : Tr := Tr.leaf [6,0,1,3,4,5] 0 [7,8,2,9] 2
def a599 : Tr := Tr.leaf [6,0,1,4,5] 0 [7,8,2,9] 2
def a600 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,9] 2
def a601 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,9] 2
def a602 : Tr := Tr.leaf [6,0,1,10,3,4,5] 0 [7,8,2,9] 2
def a603 : Tr := Tr.leaf [6,0,1,11,4,5] 0 [7,8,2,9] 2
def a604 : Tr := Tr.leaf [6,0,1,12,5] 0 [7,8,2,9] 2
def a605 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,9] 2
def a606 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,9] 2
def a607 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,2,9] 2
def a608 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,9] 2
def a609 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,9] 2
def a610 : Tr := Tr.leaf [6,0] 0 [7,1,2,9] 2
def a611 : Tr := Tr.leaf [6,0,8] 0 [7,1,2,9] 2
def a612 : Tr := Tr.leaf [6,0,10,3,4,5] 0 [7,1,2,9] 2
def a613 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,2,9] 2
def a614 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,9] 2
def a615 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,9] 2
def a616 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,9] 2
def a617 : Tr := Tr.leaf [6,0,1,9] 1 [7,8,2,10] 2
def a618 : Tr := Tr.leaf [6,0,1,9] 2 [7,8,2,10] 2
def a619 : Tr := Tr.leaf [6,0,1,9,3,4,5] 0 [7,8,2,10] 2
def a620 : Tr := Tr.leaf [6,0,1,9,4,5] 0 [7,8,2,10] 2
def a621 : Tr := Tr.leaf [6,0,1,9,5] 0 [7,8,2,10] 2
def a622 : Tr := Tr.leaf [6,0,1,9] 0 [7,8,2,10] 2
def a623 : Tr := Tr.leaf [6,0,3,4,5] 0 [7,1,2,10] 2
def a624 : Tr := Tr.leaf [6,0,4,5] 0 [7,1,2,10] 2
def a625 : Tr := Tr.leaf [6,0,5] 0 [7,1,2,10] 2
def a626 : Tr := Tr.leaf [6,0] 0 [7,1,2,10] 2
def a627 : Tr := Tr.leaf [6,0,1] 1 [7,8,2,10] 2
def a628 : Tr := Tr.leaf [6,0,1,3,4,5] 0 [7,8,2,10] 2
def a629 : Tr := Tr.leaf [6,0,1,4,5] 0 [7,8,2,10] 2
def a630 : Tr := Tr.leaf [6,0,1,5] 0 [7,8,2,10] 2
def a631 : Tr := Tr.leaf [6,0,1] 0 [7,8,2,10] 2
def a632 : Tr := Tr.leaf [6,2,3,4,5] 0 [7,1,9] 0
def a633 : Tr := Tr.leaf [6,3,4,5] 0 [7,1,2,10] 2
def a634 : Tr := Tr.leaf [6,4,5] 0 [7,1,2,10] 2
def a635 : Tr := Tr.leaf [6,5] 0 [7,1,2,10] 2
def a636 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13,14] 1
def a637 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13,14] 3
def a638 : Tr := Tr.leaf [6,0,1,10,3,11] 1 [7,2,4,5,13,14,9] 1
def a639 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13,14] 2
def a640 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13,14] 4
def a641 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3,11] 1
def a642 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,0] 0
def a643 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3] 1
def a644 : Tr := Tr.leaf [6,1,9,10,11,4,12] 0 [7,2,3,5,13,14,0] 0
def a645 : Tr := Tr.leaf [6,1,9,10,3] 0 [7,2,4,5,13,14,0] 0
def a646 : Tr := Tr.leaf [6,0,1,10,11,4,5] 0 [7,2,3,9] 1
def a647 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3] 2
def a648 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,13,14,0] 0
def a649 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,2,3,14,0] 0
def a650 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3,11] 3
def a651 : Tr := Tr.leaf [6,1,9,10,3,11] 0 [7,2,4,5,13,14,0] 0
def a652 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3,11] 0
def a653 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3,11,8] 1
def a654 : Tr := Tr.leaf [6,1,9,10,3,11] 2 [7,2,4,5,13,14,0] 0
def a655 : Tr := Tr.leaf [6,0,9,2,4,5] 0 [7,1,10,3,11] 2
def a656 : Tr := Tr.leaf [6,1,9,10,3,11,12] 0 [7,2,4,5,13,14,0] 0
def a657 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5] 1
def a658 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5] 3
def a659 : Tr := Tr.leaf [6,0,1,10,3,11,13] 0 [7,2,4,5,9] 1
def a660 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5] 2
def a661 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5] 4
def a662 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,2,4,5,14,0] 0
def a663 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13] 1
def a664 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13] 3
def a665 : Tr := Tr.leaf [6,0,1,10,3,11,14] 1 [7,2,4,5,13,9] 1
def a666 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13] 2
def a667 : Tr := Tr.leaf [6,0,9,2,4,12] 0 [7,1,10,3,11,5,13] 4
def a668 : Tr := Tr.leaf [6,8,2,3,4,5] 0 [7,1,9] 0
def a669 : Tr := Tr.leaf [6,9,2,4,12] 0 [7,1,10,3,11,5,13,14,0] 1
def a670 : Tr := Tr.leaf [6,10,2,3,4,5] 0 [7,1,9] 0
def a671 : Tr := Tr.leaf [6,11,4,5] 0 [7,1,2,10] 2
def a672 : Tr := Tr.leaf [6,12,5] 0 [7,1,2,10] 2
def a673 : Tr := Tr.leaf [6,13] 0 [7,1,2,10] 2
def a674 : Tr := Tr.leaf [6,14] 0 [7,1,2,10] 2
def a675 : Tr := Tr.leaf [6,1,2,10] 2 [7,4,5,13,14,0] 0
def a676 : Tr := Tr.leaf [6,0,1,10,3,11] 1 [7,8,2,4,5,13,14,9] 2
def a677 : Tr := Tr.leaf [6,0,9,2,3,4,5] 0 [7,1,10,8] 1
def a678 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,0] 0
def a679 : Tr := Tr.leaf [6,1,9,10,11,4,12] 0 [7,8,2,3,5,13,14,0] 0
def a680 : Tr := Tr.leaf [6,1,9,10,3] 0 [7,8,2,4,5,13,14,0] 0
def a681 : Tr := Tr.leaf [6,0,1,10,11,4,5] 0 [7,8,2,3,9] 2
def a682 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,13,14,0] 0
def a683 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [7,8,2,3,14,0] 0
def a684 : Tr := Tr.leaf [6,1,9,10,3,11] 0 [7,8,2,4,5,13,14,0] 0
def a685 : Tr := Tr.leaf [6,1,9,10,3,11] 2 [7,8,2,4,5,13,14,0] 0
def a686 : Tr := Tr.leaf [6,1,9,10,3,11,12] 0 [7,8,2,4,5,13,14,0] 0
def a687 : Tr := Tr.leaf [6,0,1,10,3,11,13] 0 [7,8,2,4,5,9] 2
def a688 : Tr := Tr.leaf [6,1,9,10,3,11,13] 0 [7,8,2,4,5,14,0] 0
def a689 : Tr := Tr.leaf [6,0,1,10,3,11,14] 1 [7,8,2,4,5,13,9] 2
def a690 : Tr := Tr.leaf [6,0,1,2,3,4,5] 0 [7,9] 0
def a691 : Tr := Tr.leaf [6,1,2,10] 2 [7,12,5,13,14,0] 0
def a692 : Tr := Tr.leaf [6,0,1,11,4,5] 0 [7,8,2,10] 2
def a693 : Tr := Tr.leaf [6,0,1,12,5] 0 [7,8,2,10] 2
def a694 : Tr := Tr.leaf [6,0,1,13] 0 [7,8,2,10] 2
def a695 : Tr := Tr.leaf [6,0,1,14] 1 [7,8,2,10] 2
def a696 : Tr := Tr.leaf [6,0,11,4,5] 0 [7,1,2,10] 2
def a697 : Tr := Tr.leaf [6,0,12,5] 0 [7,1,2,10] 2
def a698 : Tr := Tr.leaf [6,0,13] 0 [7,1,2,10] 2
def a699 : Tr := Tr.leaf [6,0,14] 1 [7,1,2,10] 2
def a700 : Tr := Tr.leaf [6,0,8] 0 [7,1,2,10] 2
def a701 : Tr := Tr.leaf [6,0,9,8] 0 [7,1,2,10] 2
def a702 : Tr := Tr.leaf [6,0,1,9,11,4,5] 0 [7,8,2,10] 2
def a703 : Tr := Tr.leaf [6,0,1,9,12,5] 0 [7,8,2,10] 2
def a704 : Tr := Tr.leaf [6,0,1,9,13] 0 [7,8,2,10] 2
def a705 : Tr := Tr.leaf [6,0,1,9,14] 1 [7,8,2,10] 2
def a706 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,0] 0
def a707 : Tr := Tr.leaf [6,1,9,10,3,4] 1 [7,8,2,12,5,13,14,0] 0
def a708 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4] 2
def a709 : Tr := Tr.leaf [6,1,9,10,3,4] 4 [7,8,2,12,5,13,14,0] 0
def a710 : Tr := Tr.leaf [6,1,9,10,3,4] 0 [7,8,2,12,5,13,14,0] 0
def a711 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4] 0
def a712 : Tr := Tr.leaf [6,0,1,9,10,3,11,5] 0 [7,8,2,4] 1
def a713 : Tr := Tr.leaf [6,1,9,10,3,4] 2 [7,8,2,12,5,13,14,0] 0
def a714 : Tr := Tr.leaf [6,1,9,10,3,4] 3 [7,8,2,12,5,13,14,0] 0
def a715 : Tr := Tr.leaf [6,1,9,10,3,4,11] 5 [7,8,2,12,5,13,14,0] 0
def a716 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,13,14,0] 0
def a717 : Tr := Tr.leaf [6,1,9,10,3,11,5] 0 [7,8,2,4,14,0] 0
def a718 : Tr := Tr.leaf [6,0,1,2,3,4,5] 0 [7,8] 0
def a719 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,8,9,10,3,11,5,13,14,0] 0
def a720 : Tr := Tr.leaf [6,1,2,4,12] 0 [7,8,10,3,11,5,13,14,0] 0
def a721 : Tr := Tr.leaf [6,1,2,3,4,12] 0 [7,8,11,5,13,14,0] 0
def a722 : Tr := Tr.leaf [6,1,2,3,4] 1 [7,8,12,5,13,14,0] 0
def a723 : Tr := Tr.leaf [6,1,2,3,4] 3 [7,8,12,5,13,14,0] 0
def a724 : Tr := Tr.leaf [6,1,2,3,4] 0 [7,8,12,5,13,14,0] 0
def a725 : Tr := Tr.leaf [6,1,2,3,4,9] 2 [7,8,12,5,13,14,0] 0
def a726 : Tr := Tr.leaf [6,1,2,3,4,10] 2 [7,8,12,5,13,14,0] 0
def a727 : Tr := Tr.leaf [6,1,2,3,4,11] 4 [7,8,12,5,13,14,0] 0
def a728 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,8,13,14,0] 0
def a729 : Tr := Tr.leaf [6,1,2,3,4,5] 0 [7,8,14,0] 0

def T1 : Tr :=
(B 0 2 (B 11 0 (B 14 1 a20
(B 14 2 a21
(B 14 3 a22
(B 14 4 a23
(B 14 5 a24
(B 14 7 a25
(B 14 8 a26
(B 14 9 a27
(B 14 10 a28
(B 14 11 a29
(B 14 12 a30
(B 14 13 a31
(X 14)))))))))))))
(B 11 1 a32
(B 11 2 (B 10 0 a33
(B 10 1 a34
(B 10 4 a35
(B 10 5 a36
(B 10 6 a37
(B 10 7 a38
(B 10 8 a39
(B 10 9 a40
(B 10 11 (B 3 0 a41
(B 3 1 a42
(B 3 2 a43
(B 3 5 a44
(B 3 6 a45
(B 3 7 a46
(B 3 8 a47
(B 3 9 a48
(B 3 10 a49
(B 3 12 a50
(B 3 13 a51
(B 3 14 a52
(X 3)))))))))))))
(B 10 12 a53
(B 10 13 a54
(B 10 14 a55
(X 10)))))))))))))
(B 11 3 a56
(B 11 6 a57
(B 11 7 a58
(B 11 8 a59
(B 11 9 a60
(B 11 10 a61
(B 11 12 a62
(B 11 13 (B 5 0 a63
(B 5 1 a64
(B 5 2 a65
(B 5 3 a66
(B 5 4 a67
(B 5 7 a68
(B 5 8 a69
(B 5 9 a70
(B 5 10 a71
(B 5 11 a72
(B 5 12 a73
(B 5 14 a74
(X 5)))))))))))))
(B 11 14 (B 13 0 a75
(B 13 1 a76
(B 13 2 a77
(B 13 3 a78
(B 13 4 a79
(B 13 5 a80
(B 13 7 a81
(B 13 8 a82
(B 13 9 a83
(B 13 10 a84
(B 13 11 a85
(B 13 12 a86
(X 13)))))))))))))
(X 11)))))))))))))
(B 0 3 a87
(B 0 4 a88
(B 0 5 a89
(B 0 6 a90
(B 0 8 a91
(B 0 9 a92
(B 0 10 a93
(B 0 11 a94
(B 0 12 a95
(B 0 13 a96
(B 0 14 a97
(X 0)))))))))))))

def T2 : Tr :=
(B 0 2 (B 11 0 (B 14 1 a20
(B 14 2 a101
(B 14 3 a22
(B 14 4 a102
(B 14 5 a103
(B 14 7 a104
(B 14 8 a105
(B 14 9 a27
(B 14 10 a28
(B 14 11 a29
(B 14 12 a106
(B 14 13 a107
(X 14)))))))))))))
(B 11 1 a32
(B 11 2 (B 10 0 a108
(B 10 1 a109
(B 10 4 a110
(B 10 5 a111
(B 10 6 a112
(B 10 7 a38
(B 10 8 a113
(B 10 9 a114
(B 10 11 (B 3 0 a115
(B 3 1 a42
(B 3 2 a116
(B 3 5 a117
(B 3 6 a118
(B 3 7 a119
(B 3 8 a120
(B 3 9 a48
(B 3 10 a49
(B 3 12 a121
(B 3 13 a122
(B 3 14 a123
(X 3)))))))))))))
(B 10 12 a124
(B 10 13 a125
(B 10 14 a126
(X 10)))))))))))))
(B 11 3 a56
(B 11 6 a127
(B 11 7 a58
(B 11 8 a59
(B 11 9 a60
(B 11 10 a61
(B 11 12 a128
(B 11 13 (B 5 0 a129
(B 5 1 a64
(B 5 2 a130
(B 5 3 a66
(B 5 4 a131
(B 5 7 a132
(B 5 8 a133
(B 5 9 a70
(B 5 10 a71
(B 5 11 a72
(B 5 12 a134
(B 5 14 a135
(X 5)))))))))))))
(B 11 14 (B 13 0 a136
(B 13 1 a76
(B 13 2 a137
(B 13 3 a78
(B 13 4 a138
(B 13 5 a139
(B 13 7 a140
(B 13 8 a141
(B 13 9 a83
(B 13 10 a84
(B 13 11 a85
(B 13 12 a142
(X 13)))))))))))))
(X 11)))))))))))))
(B 0 3 a87
(B 0 4 a88
(B 0 5 a89
(B 0 6 a90
(B 0 8 a91
(B 0 9 a92
(B 0 10 a93
(B 0 11 a94
(B 0 12 a95
(B 0 13 a96
(B 0 14 a97
(X 0)))))))))))))

def T3 : Tr :=
(B 0 2 a158
(B 0 3 a159
(B 0 4 (B 14 1 a160
(B 14 2 a161
(B 14 3 a162
(B 14 4 (B 11 0 a23
(B 11 1 a163
(B 11 2 a164
(B 11 3 a165
(B 11 6 a166
(B 11 7 a167
(B 11 8 a168
(B 11 9 a169
(B 11 10 a170
(B 11 12 a171
(B 11 13 (B 5 0 a172
(B 5 1 a173
(B 5 2 a65
(B 5 3 a174
(B 5 4 a67
(B 5 7 a68
(B 5 8 a69
(B 5 9 a175
(B 5 10 a176
(B 5 11 a177
(B 5 12 a73
(B 5 14 a178
(X 5)))))))))))))
(B 11 14 (B 13 0 a179
(B 13 1 a180
(B 13 2 a77
(B 13 3 a181
(B 13 4 a79
(B 13 5 a80
(B 13 7 a81
(B 13 8 a82
(B 13 9 a182
(B 13 10 a183
(B 13 11 a184
(B 13 12 a86
(X 13)))))))))))))
(X 11)))))))))))))
(B 14 5 a185
(B 14 7 a186
(B 14 8 a187
(B 14 9 a188
(B 14 10 a189
(B 14 11 a190
(B 14 12 (B 11 0 a30
(B 11 1 a191
(B 11 2 a164
(B 11 3 a192
(B 11 6 a193
(B 11 7 a167
(B 11 8 a194
(B 11 9 a195
(B 11 10 a196
(B 11 12 a197
(B 11 13 a198
(B 11 14 a199
(X 11)))))))))))))
(B 14 13 a200
(X 14)))))))))))))
(B 0 5 a201
(B 0 6 a202
(B 0 8 a203
(B 0 9 a204
(B 0 10 a205
(B 0 11 a206
(B 0 12 (B 14 1 a207
(B 14 2 a208
(B 14 3 a209
(B 14 4 a210
(B 14 5 a211
(B 14 7 a212
(B 14 8 a213
(B 14 9 a214
(B 14 10 a215
(B 14 11 a216
(B 14 12 (B 11 0 a30
(B 11 1 a191
(B 11 2 a217
(B 11 3 a192
(B 11 6 a193
(B 11 7 a218
(B 11 8 a194
(B 11 9 a195
(B 11 10 a196
(B 11 12 a219
(B 11 13 (B 5 0 a220
(B 5 1 a221
(B 5 2 a65
(B 5 3 a222
(B 5 4 a67
(B 5 7 a68
(B 5 8 a69
(B 5 9 a223
(B 5 10 a224
(B 5 11 a225
(B 5 12 a73
(B 5 14 a226
(X 5)))))))))))))
(B 11 14 (B 13 0 a227
(B 13 1 a228
(B 13 2 a77
(B 13 3 a229
(B 13 4 a79
(B 13 5 a80
(B 13 7 a81
(B 13 8 a82
(B 13 9 a230
(B 13 10 a231
(B 13 11 a232
(B 13 12 a86
(X 13)))))))))))))
(X 11)))))))))))))
(B 14 13 a233
(X 14)))))))))))))
(B 0 13 a234
(B 0 14 a235
(X 0)))))))))))))

def T4 : Tr :=
(B 3 0 a338
(B 3 1 a339
(B 3 2 (B 9 0 a340
(B 9 1 a341
(B 9 3 (B 10 0 a342
(B 10 1 a343
(B 10 4 a344
(B 10 5 a345
(B 10 6 a346
(B 10 7 (B 0 2 a347
(B 0 3 a348
(B 0 4 a349
(B 0 5 a350
(B 0 6 a351
(B 0 8 a352
(B 0 9 (B 1 0 a353
(B 1 3 a354
(B 1 4 a355
(B 1 5 a356
(B 1 6 a357
(B 1 7 a358
(B 1 8 a359
(B 1 10 a360
(B 1 11 a361
(B 1 12 a362
(B 1 13 a363
(B 1 14 a364
(X 1)))))))))))))
(B 0 10 a365
(B 0 11 a366
(B 0 12 a367
(B 0 13 a368
(B 0 14 a369
(X 0)))))))))))))
(B 10 8 a370
(B 10 9 a371
(B 10 11 a43
(B 10 12 a372
(B 10 13 a373
(B 10 14 a374
(X 10)))))))))))))
(B 9 4 a375
(B 9 5 a376
(B 9 6 a377
(B 9 7 (B 0 2 a378
(B 0 3 a379
(B 0 4 a349
(B 0 5 a350
(B 0 6 a351
(B 0 8 a380
(B 0 9 (B 1 0 a353
(B 1 3 a354
(B 1 4 a355
(B 1 5 a356
(B 1 6 a357
(B 1 7 a358
(B 1 8 a359
(B 1 10 a381
(B 1 11 a361
(B 1 12 a362
(B 1 13 a363
(B 1 14 a364
(X 1)))))))))))))
(B 0 10 a382
(B 0 11 a366
(B 0 12 a367
(B 0 13 a368
(B 0 14 a369
(X 0)))))))))))))
(B 9 8 a383
(B 9 11 a384
(B 9 12 a385
(B 9 13 a386
(B 9 14 a387
(X 9)))))))))))))
(B 3 5 a388
(B 3 6 a389
(B 3 7 (B 9 0 a390
(B 9 1 a391
(B 9 3 (B 0 2 a392
(B 0 3 (B 10 0 a393
(B 10 1 a394
(B 10 4 a395
(B 10 5 a396
(B 10 6 a397
(B 10 7 a244
(B 10 8 a398
(B 10 9 a399
(B 10 11 a46
(B 10 12 a400
(B 10 13 a401
(B 10 14 a402
(X 10)))))))))))))
(B 0 4 a403
(B 0 5 a404
(B 0 6 a405
(B 0 8 a406
(B 0 9 (B 1 0 a407
(B 1 3 a408
(B 1 4 a409
(B 1 5 a410
(B 1 6 a411
(B 1 7 a254
(B 1 8 a412
(B 1 10 a413
(B 1 11 a414
(B 1 12 a415
(B 1 13 a416
(B 1 14 a417
(X 1)))))))))))))
(B 0 10 a418
(B 0 11 a419
(B 0 12 a420
(B 0 13 a421
(B 0 14 a422
(X 0)))))))))))))
(B 9 4 a423
(B 9 5 a424
(B 9 6 a425
(B 9 7 (B 0 2 a275
(B 0 3 a276
(B 0 4 a403
(B 0 5 a404
(B 0 6 a405
(B 0 8 a278
(B 0 9 (B 1 0 a407
(B 1 3 a408
(B 1 4 a409
(B 1 5 a410
(B 1 6 a411
(B 1 7 a254
(B 1 8 a412
(B 1 10 a413
(B 1 11 a414
(B 1 12 a415
(B 1 13 a416
(B 1 14 a417
(X 1)))))))))))))
(B 0 10 a280
(B 0 11 a419
(B 0 12 a420
(B 0 13 a421
(B 0 14 a422
(X 0)))))))))))))
(B 9 8 a426
(B 9 11 a427
(B 9 12 a428
(B 9 13 a429
(B 9 14 a430
(X 9)))))))))))))
(B 3 8 a431
(B 3 9 a432
(B 3 10 a433
(B 3 12 a434
(B 3 13 a435
(B 3 14 a436
(X 3)))))))))))))

def T5 : Tr :=
(B 12 0 a157
(B 12 1 T3
(B 12 2 a236
(B 12 3 (B 9 0 a237
(B 9 1 a238
(B 9 3 (B 10 0 a239
(B 10 1 a240
(B 10 4 a241
(B 10 5 a242
(B 10 6 a243
(B 10 7 (B 0 2 a38
(B 0 3 a244
(B 0 4 a245
(B 0 5 a246
(B 0 6 a247
(B 0 8 a248
(B 0 9 (B 1 0 a249
(B 1 3 a250
(B 1 4 a251
(B 1 5 a252
(B 1 6 a253
(B 1 7 a254
(B 1 8 a255
(B 1 10 a256
(B 1 11 a257
(B 1 12 a258
(B 1 13 a259
(B 1 14 a260
(X 1)))))))))))))
(B 0 10 a261
(B 0 11 a262
(B 0 12 a263
(B 0 13 a264
(B 0 14 a265
(X 0)))))))))))))
(B 10 8 a266
(B 10 9 a267
(B 10 11 a268
(B 10 12 a269
(B 10 13 a270
(B 10 14 a271
(X 10)))))))))))))
(B 9 4 a272
(B 9 5 a273
(B 9 6 a274
(B 9 7 (B 0 2 a275
(B 0 3 a276
(B 0 4 a277
(B 0 5 a246
(B 0 6 a247
(B 0 8 a278
(B 0 9 (B 1 0 a249
(B 1 3 a250
(B 1 4 a251
(B 1 5 a252
(B 1 6 a253
(B 1 7 a254
(B 1 8 a255
(B 1 10 a279
(B 1 11 a257
(B 1 12 a258
(B 1 13 a259
(B 1 14 a260
(X 1)))))))))))))
(B 0 10 a280
(B 0 11 a281
(B 0 12 a282
(B 0 13 a264
(B 0 14 a265
(X 0)))))))))))))
(B 9 8 a283
(B 9 11 a284
(B 9 12 a285
(B 9 13 a286
(B 9 14 a287
(X 9)))))))))))))
(B 12 4 a288
(B 12 7 a289
(B 12 8 a290
(B 12 9 (B 1 0 a291
(B 1 3 a292
(B 1 4 a293
(B 1 5 a294
(B 1 6 a295
(B 1 7 (B 0 2 a296
(B 0 3 a297
(B 0 4 a298
(B 0 5 a299
(B 0 6 a300
(B 0 8 a301
(B 0 9 a254
(B 0 10 a302
(B 0 11 a303
(B 0 12 a304
(B 0 13 a305
(B 0 14 a306
(X 0)))))))))))))
(B 1 8 a307
(B 1 10 a308
(B 1 11 a309
(B 1 12 a310
(B 1 13 a311
(B 1 14 a312
(X 1)))))))))))))
(B 12 10 (B 9 0 a313
(B 9 1 a314
(B 9 3 a315
(B 9 4 a272
(B 9 5 a316
(B 9 6 a317
(B 9 7 (B 0 2 a275
(B 0 3 a276
(B 0 4 a277
(B 0 5 a318
(B 0 6 a319
(B 0 8 a278
(B 0 9 (B 1 0 a320
(B 1 3 a321
(B 1 4 a322
(B 1 5 a323
(B 1 6 a324
(B 1 7 a254
(B 1 8 a325
(B 1 10 a326
(B 1 11 a327
(B 1 12 a328
(B 1 13 a329
(B 1 14 a330
(X 1)))))))))))))
(B 0 10 a280
(B 0 11 a281
(B 0 12 a331
(B 0 13 a332
(B 0 14 a333
(X 0)))))))))))))
(B 9 8 a334
(B 9 11 a335
(B 9 12 a285
(B 9 13 a336
(B 9 14 a337
(X 9)))))))))))))
(B 12 11 T4
(B 12 13 a437
(B 12 14 a438
(X 12)))))))))))))

def T6 : Tr :=
(B 0 2 a158
(B 0 3 a159
(B 0 4 (B 14 1 a160
(B 14 2 a161
(B 14 3 a162
(B 14 4 (B 11 0 a102
(B 11 1 a443
(B 11 2 a164
(B 11 3 a444
(B 11 6 a445
(B 11 7 a167
(B 11 8 a446
(B 11 9 a447
(B 11 10 a448
(B 11 12 a449
(B 11 13 (B 5 0 a450
(B 5 1 a173
(B 5 2 a130
(B 5 3 a174
(B 5 4 a131
(B 5 7 a132
(B 5 8 a133
(B 5 9 a175
(B 5 10 a176
(B 5 11 a177
(B 5 12 a134
(B 5 14 a451
(X 5)))))))))))))
(B 11 14 (B 13 0 a452
(B 13 1 a180
(B 13 2 a137
(B 13 3 a181
(B 13 4 a138
(B 13 5 a139
(B 13 7 a140
(B 13 8 a141
(B 13 9 a182
(B 13 10 a183
(B 13 11 a184
(B 13 12 a142
(X 13)))))))))))))
(X 11)))))))))))))
(B 14 5 a185
(B 14 7 a186
(B 14 8 a187
(B 14 9 a188
(B 14 10 a189
(B 14 11 a190
(B 14 12 (B 11 0 a106
(B 11 1 a453
(B 11 2 a164
(B 11 3 a454
(B 11 6 a455
(B 11 7 a167
(B 11 8 a446
(B 11 9 a456
(B 11 10 a457
(B 11 12 a197
(B 11 13 a198
(B 11 14 a199
(X 11)))))))))))))
(B 14 13 a200
(X 14)))))))))))))
(B 0 5 a201
(B 0 6 a202
(B 0 8 a203
(B 0 9 a204
(B 0 10 a205
(B 0 11 a206
(B 0 12 (B 14 1 a207
(B 14 2 a208
(B 14 3 a209
(B 14 4 a210
(B 14 5 a211
(B 14 7 a212
(B 14 8 a213
(B 14 9 a214
(B 14 10 a215
(B 14 11 a216
(B 14 12 (B 6 2 a15
(B 6 3 a458
(B 6 4 a459
(B 6 5 a460
(B 6 7 (B 11 0 a106
(B 11 1 a453
(B 11 2 a217
(B 11 3 a454
(B 11 6 a455
(B 11 7 a218
(B 11 8 a461
(B 11 9 a456
(B 11 10 a457
(B 11 12 a462
(B 11 13 (B 5 0 a463
(B 5 1 a221
(B 5 2 a130
(B 5 3 a222
(B 5 4 a131
(B 5 7 a132
(B 5 8 a133
(B 5 9 a223
(B 5 10 a224
(B 5 11 a225
(B 5 12 a134
(B 5 14 a464
(X 5)))))))))))))
(B 11 14 (B 13 0 a465
(B 13 1 a228
(B 13 2 a137
(B 13 3 a229
(B 13 4 a138
(B 13 5 a139
(B 13 7 a140
(B 13 8 a141
(B 13 9 a230
(B 13 10 a231
(B 13 11 a232
(B 13 12 a142
(X 13)))))))))))))
(X 11)))))))))))))
(B 6 8 a149
(B 6 9 a466
(B 6 10 a467
(B 6 11 a468
(B 6 12 a469
(B 6 13 a470
(B 6 14 a471
(X 6)))))))))))))
(B 14 13 a233
(X 14)))))))))))))
(B 0 13 a234
(B 0 14 a235
(X 0)))))))))))))

def T7 : Tr :=
(B 12 0 a442
(B 12 1 T6
(B 12 2 a472
(B 12 3 (B 10 0 a473
(B 10 1 a474
(B 10 4 a475
(B 10 5 a476
(B 10 6 a477
(B 10 7 (B 0 2 a38
(B 0 3 a244
(B 0 4 a245
(B 0 5 a246
(B 0 6 a247
(B 0 8 a248
(B 0 9 (B 1 0 a478
(B 1 3 a250
(B 1 4 a251
(B 1 5 a479
(B 1 6 a480
(B 1 7 a254
(B 1 8 a481
(B 1 10 a256
(B 1 11 a482
(B 1 12 a258
(B 1 13 a483
(B 1 14 a484
(X 1)))))))))))))
(B 0 10 (B 9 0 a485
(B 9 1 a486
(B 9 3 a261
(B 9 4 a487
(B 9 5 a488
(B 9 6 a489
(B 9 7 a280
(B 9 8 a490
(B 9 11 a491
(B 9 12 a492
(B 9 13 a493
(B 9 14 a494
(X 9)))))))))))))
(B 0 11 a262
(B 0 12 a263
(B 0 13 a264
(B 0 14 a265
(X 0)))))))))))))
(B 10 8 (B 0 2 a113
(B 0 3 a495
(B 0 4 a496
(B 0 5 a246
(B 0 6 a247
(B 0 8 a497
(B 0 9 a498
(B 0 10 a499
(B 0 11 a500
(B 0 12 a501
(B 0 13 a264
(B 0 14 a265
(X 0)))))))))))))
(B 10 9 a502
(B 10 11 a503
(B 10 12 a504
(B 10 13 a505
(B 10 14 a506
(X 10)))))))))))))
(B 12 4 a507
(B 12 7 a508
(B 12 8 a509
(B 12 9 (B 1 0 a510
(B 1 3 a511
(B 1 4 a512
(B 1 5 a513
(B 1 6 a514
(B 1 7 (B 0 2 a296
(B 0 3 a297
(B 0 4 a298
(B 0 5 a299
(B 0 6 a300
(B 0 8 a301
(B 0 9 a254
(B 0 10 a302
(B 0 11 a303
(B 0 12 a304
(B 0 13 a305
(B 0 14 a306
(X 0)))))))))))))
(B 1 8 (B 0 2 a515
(B 0 3 a516
(B 0 4 a517
(B 0 5 a299
(B 0 6 a300
(B 0 8 a518
(B 0 9 a481
(B 0 10 a519
(B 0 11 a520
(B 0 12 a521
(B 0 13 a305
(B 0 14 a306
(X 0)))))))))))))
(B 1 10 a522
(B 1 11 a523
(B 1 12 a524
(B 1 13 a525
(B 1 14 a526
(X 1)))))))))))))
(B 12 10 (B 9 0 a527
(B 9 1 a528
(B 9 3 a529
(B 9 4 a530
(B 9 5 a531
(B 9 6 a532
(B 9 7 (B 0 2 a275
(B 0 3 a276
(B 0 4 a277
(B 0 5 a318
(B 0 6 a319
(B 0 8 a278
(B 0 9 (B 1 0 a533
(B 1 3 a534
(B 1 4 a322
(B 1 5 a535
(B 1 6 a536
(B 1 7 a254
(B 1 8 a481
(B 1 10 a326
(B 1 11 a537
(B 1 12 a328
(B 1 13 a538
(B 1 14 a539
(X 1)))))))))))))
(B 0 10 a280
(B 0 11 a281
(B 0 12 a331
(B 0 13 a332
(B 0 14 a333
(X 0)))))))))))))
(B 9 8 (B 0 2 a540
(B 0 3 a541
(B 0 4 a542
(B 0 5 a318
(B 0 6 a319
(B 0 8 a543
(B 0 9 a544
(B 0 10 a490
(B 0 11 a545
(B 0 12 a546
(B 0 13 a332
(B 0 14 a333
(X 0)))))))))))))
(B 9 11 a547
(B 9 12 a548
(B 9 13 a549
(B 9 14 a550
(X 9)))))))))))))
(B 12 11 (B 10 0 a551
(B 10 1 a552
(B 10 4 a475
(B 10 5 a553
(B 10 6 a554
(B 10 7 (B 0 2 a38
(B 0 3 a244
(B 0 4 a245
(B 0 5 a404
(B 0 6 a405
(B 0 8 a248
(B 0 9 (B 1 0 a555
(B 1 3 a354
(B 1 4 a556
(B 1 5 a557
(B 1 6 a558
(B 1 7 a254
(B 1 8 a481
(B 1 10 a256
(B 1 11 a559
(B 1 12 a560
(B 1 13 a561
(B 1 14 a562
(X 1)))))))))))))
(B 0 10 (B 9 0 a563
(B 9 1 a564
(B 9 3 a365
(B 9 4 a565
(B 9 5 a566
(B 9 6 a567
(B 9 7 a280
(B 9 8 a490
(B 9 11 a568
(B 9 12 a569
(B 9 13 a570
(B 9 14 a571
(X 9)))))))))))))
(B 0 11 a262
(B 0 12 a572
(B 0 13 a421
(B 0 14 a422
(X 0)))))))))))))
(B 10 8 (B 0 2 a113
(B 0 3 a495
(B 0 4 a496
(B 0 5 a404
(B 0 6 a405
(B 0 8 a573
(B 0 9 a574
(B 0 10 a575
(B 0 11 a500
(B 0 12 a576
(B 0 13 a421
(B 0 14 a422
(X 0)))))))))))))
(B 10 9 a577
(B 10 11 (B 3 0 a578
(B 3 1 a579
(B 3 2 a116
(B 3 5 a580
(B 3 6 a581
(B 3 7 a119
(B 3 8 a120
(B 3 9 a582
(B 3 10 a583
(B 3 12 a584
(B 3 13 a585
(B 3 14 a586
(X 3)))))))))))))
(B 10 12 a504
(B 10 13 a587
(B 10 14 a588
(X 10)))))))))))))
(B 12 13 a589
(B 12 14 a590
(X 12)))))))))))))

def T8 : Tr :=
(B 6 2 a632
(B 6 3 a633
(B 6 4 a634
(B 6 5 a635
(B 6 7 (B 11 0 (B 14 1 a636
(B 14 2 a21
(B 14 3 a637
(B 14 4 a23
(B 14 5 a24
(B 14 7 a25
(B 14 8 a26
(B 14 9 a638
(B 14 10 a639
(B 14 11 a640
(B 14 12 a30
(B 14 13 a31
(X 14)))))))))))))
(B 11 1 a641
(B 11 2 (B 10 0 a33
(B 10 1 a34
(B 10 4 a35
(B 10 5 a36
(B 10 6 a37
(B 10 7 a256
(B 10 8 a39
(B 10 9 a40
(B 10 11 (B 3 0 a642
(B 3 1 a643
(B 3 2 a43
(B 3 5 a644
(B 3 6 a645
(B 3 7 a46
(B 3 8 a47
(B 3 9 a646
(B 3 10 a647
(B 3 12 a434
(B 3 13 a648
(B 3 14 a649
(X 3)))))))))))))
(B 10 12 a53
(B 10 13 a54
(B 10 14 a55
(X 10)))))))))))))
(B 11 3 a650
(B 11 6 a651
(B 11 7 a652
(B 11 8 a653
(B 11 9 a654
(B 11 10 a655
(B 11 12 a656
(B 11 13 (B 5 0 a220
(B 5 1 a657
(B 5 2 a65
(B 5 3 a658
(B 5 4 a67
(B 5 7 a68
(B 5 8 a69
(B 5 9 a659
(B 5 10 a660
(B 5 11 a661
(B 5 12 a73
(B 5 14 a662
(X 5)))))))))))))
(B 11 14 (B 13 0 a227
(B 13 1 a663
(B 13 2 a77
(B 13 3 a664
(B 13 4 a79
(B 13 5 a80
(B 13 7 a81
(B 13 8 a82
(B 13 9 a665
(B 13 10 a666
(B 13 11 a667
(B 13 12 a86
(X 13)))))))))))))
(X 11)))))))))))))
(B 6 8 a668
(B 6 9 a669
(B 6 10 a670
(B 6 11 a671
(B 6 12 a672
(B 6 13 a673
(B 6 14 a674
(X 6)))))))))))))

def T9 : Tr :=
(B 6 2 a632
(B 6 3 a633
(B 6 4 a634
(B 6 5 a635
(B 6 7 (B 11 0 (B 14 1 a636
(B 14 2 a101
(B 14 3 a637
(B 14 4 a102
(B 14 5 a103
(B 14 7 a104
(B 14 8 a105
(B 14 9 a676
(B 14 10 a639
(B 14 11 a640
(B 14 12 a106
(B 14 13 a107
(X 14)))))))))))))
(B 11 1 a641
(B 11 2 (B 10 0 a108
(B 10 1 a109
(B 10 4 a110
(B 10 5 a111
(B 10 6 a112
(B 10 7 a256
(B 10 8 a677
(B 10 9 a114
(B 10 11 (B 3 0 a678
(B 3 1 a643
(B 3 2 a116
(B 3 5 a679
(B 3 6 a680
(B 3 7 a119
(B 3 8 a120
(B 3 9 a681
(B 3 10 a647
(B 3 12 a584
(B 3 13 a682
(B 3 14 a683
(X 3)))))))))))))
(B 10 12 a124
(B 10 13 a125
(B 10 14 a126
(X 10)))))))))))))
(B 11 3 a650
(B 11 6 a684
(B 11 7 a652
(B 11 8 a653
(B 11 9 a685
(B 11 10 a655
(B 11 12 a686
(B 11 13 (B 5 0 a463
(B 5 1 a657
(B 5 2 a130
(B 5 3 a658
(B 5 4 a131
(B 5 7 a132
(B 5 8 a133
(B 5 9 a687
(B 5 10 a660
(B 5 11 a661
(B 5 12 a134
(B 5 14 a688
(X 5)))))))))))))
(B 11 14 (B 13 0 a465
(B 13 1 a663
(B 13 2 a137
(B 13 3 a664
(B 13 4 a138
(B 13 5 a139
(B 13 7 a140
(B 13 8 a141
(B 13 9 a689
(B 13 10 a666
(B 13 11 a667
(B 13 12 a142
(X 13)))))))))))))
(X 11)))))))))))))
(B 6 8 a668
(B 6 9 a669
(B 6 10 a670
(B 6 11 a671
(B 6 12 a672
(B 6 13 a673
(B 6 14 a674
(X 6)))))))))))))

def T10 : Tr :=
(B 2 0 a2
(B 2 1 (B 6 2 a15
(B 6 3 a16
(B 6 4 a17
(B 6 5 a18
(B 6 7 (B 7 0 a19
(B 7 2 T1
(B 7 3 a98
(B 7 4 a99
(B 7 5 a100
(B 7 6 T2
(B 7 9 a143
(B 7 10 a144
(B 7 11 a145
(B 7 12 a146
(B 7 13 a147
(B 7 14 a148
(X 7)))))))))))))
(B 6 8 a149
(B 6 9 a150
(B 6 10 a151
(B 6 11 a152
(B 6 12 a153
(B 6 13 a154
(B 6 14 a155
(X 6)))))))))))))
(B 2 5 a4
(B 2 6 (B 7 0 a156
(B 7 2 T5
(B 7 3 a439
(B 7 4 a440
(B 7 5 a441
(B 7 6 T7
(B 7 9 a591
(B 7 10 a592
(B 7 11 a593
(B 7 12 a594
(B 7 13 a595
(B 7 14 a596
(X 7)))))))))))))
(B 2 7 a6
(B 2 8 a7
(B 2 9 (B 0 2 (B 1 0 a597
(B 1 3 a598
(B 1 4 a599
(B 1 5 a600
(B 1 6 a601
(B 1 7 a296
(B 1 8 a515
(B 1 10 a602
(B 1 11 a603
(B 1 12 a604
(B 1 13 a605
(B 1 14 a606
(X 1)))))))))))))
(B 0 3 a607
(B 0 4 a608
(B 0 5 a609
(B 0 6 a610
(B 0 8 a611
(B 0 9 (B 1 0 a597
(B 1 3 a598
(B 1 4 a599
(B 1 5 a600
(B 1 6 a601
(B 1 7 a254
(B 1 8 a481
(B 1 10 a602
(B 1 11 a603
(B 1 12 a604
(B 1 13 a605
(B 1 14 a606
(X 1)))))))))))))
(B 0 10 a612
(B 0 11 a613
(B 0 12 a614
(B 0 13 a615
(B 0 14 a616
(X 0)))))))))))))
(B 2 10 (B 9 0 a617
(B 9 1 a618
(B 9 3 a619
(B 9 4 a620
(B 9 5 a621
(B 9 6 a622
(B 9 7 (B 0 2 a275
(B 0 3 a623
(B 0 4 a624
(B 0 5 a625
(B 0 6 a626
(B 0 8 a278
(B 0 9 (B 1 0 a627
(B 1 3 a628
(B 1 4 a629
(B 1 5 a630
(B 1 6 a631
(B 1 7 a254
(B 1 8 a481
(B 1 10 (B 7 0 a156
(B 7 2 T8
(B 7 3 a439
(B 7 4 a675
(B 7 5 a441
(B 7 6 T9
(B 7 9 a690
(B 7 10 a592
(B 7 11 a593
(B 7 12 a691
(B 7 13 a595
(B 7 14 a596
(X 7)))))))))))))
(B 1 11 a692
(B 1 12 a693
(B 1 13 a694
(B 1 14 a695
(X 1)))))))))))))
(B 0 10 a280
(B 0 11 a696
(B 0 12 a697
(B 0 13 a698
(B 0 14 a699
(X 0)))))))))))))
(B 9 8 (B 0 2 a540
(B 0 3 a623
(B 0 4 a624
(B 0 5 a625
(B 0 6 a626
(B 0 8 a700
(B 0 9 a701
(B 0 10 a490
(B 0 11 a696
(B 0 12 a697
(B 0 13 a698
(B 0 14 a699
(X 0)))))))))))))
(B 9 11 a702
(B 9 12 a703
(B 9 13 a704
(B 9 14 a705
(X 9)))))))))))))
(B 2 11 a10
(B 2 12 (B 4 0 a706
(B 4 1 a707
(B 4 2 a708
(B 4 3 a709
(B 4 6 a710
(B 4 7 a711
(B 4 8 a712
(B 4 9 a713
(B 4 10 a714
(B 4 11 a715
(B 4 13 a716
(B 4 14 a717
(X 4)))))))))))))
(B 2 13 a12
(B 2 14 a13
(X 2)))))))))))))

def T0 : Tr :=
(B 8 0 a0
(B 8 3 a1
(B 8 4 (B 2 0 a2
(B 2 1 a3
(B 2 5 a4
(B 2 6 a5
(B 2 7 a6
(B 2 8 a7
(B 2 9 a8
(B 2 10 a9
(B 2 11 a10
(B 2 12 a11
(B 2 13 a12
(B 2 14 a13
(X 2)))))))))))))
(B 8 5 a14
(B 8 6 T10
(B 8 7 a718
(B 8 9 a719
(B 8 10 a720
(B 8 11 a721
(B 8 12 (B 4 0 a706
(B 4 1 a722
(B 4 2 a708
(B 4 3 a723
(B 4 6 a724
(B 4 7 a711
(B 4 8 a712
(B 4 9 a725
(B 4 10 a726
(B 4 11 a727
(B 4 13 a716
(B 4 14 a717
(X 4)))))))))))))
(B 8 13 a728
(B 8 14 a729
(X 8)))))))))))))

theorem T0_ok : chk N0 15 6 7 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30184_aux

open PEqualNP.Outside.L_lib_30184_aux in
theorem PEqualNP.Outside.L_lib_30184 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 15 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 15 6 7 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
