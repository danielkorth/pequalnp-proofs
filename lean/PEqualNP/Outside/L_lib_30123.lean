import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30123_aux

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

def N0 : List (List ℕ) := [[7, 13], [2, 8], [3, 5], [5, 11], [0, 6], [6, 12], [0, 7], [1, 2], [2, 9], [3, 10], [2, 3], [5, 6], [4, 6], [1, 7]]

def G0 : List (ℕ × ℕ) := [(0, 7), (0, 13), (1, 2), (1, 8), (2, 3), (2, 5), (3, 5), (3, 11), (4, 0), (4, 6), (5, 6), (5, 12), (6, 0), (6, 7), (7, 1), (7, 2), (8, 2), (8, 9), (9, 3), (9, 10), (10, 2), (10, 3), (11, 5), (11, 6), (12, 4), (12, 6), (13, 1), (13, 7)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [0,13,1,8,9,3,11] 0 [4,6,7,2,5] 1
def a1 : Tr := Tr.leaf [0,13,1,8,9,3,11] 2 [4,6,7,2,5] 1
def a2 : Tr := Tr.leaf [0,13,1,8,9,3] 0 [4,6,7,2,5] 1
def a3 : Tr := Tr.leaf [0,13,1,8,9,3] 2 [4,6,7,2,5] 1
def a4 : Tr := Tr.leaf [0,7] 0 [4,1,2,3] 2
def a5 : Tr := Tr.leaf [0,7,3,11,6] 0 [4,1,2,5,12] 0
def a6 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7] 0
def a7 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,3] 2
def a8 : Tr := Tr.leaf [0,7,6] 0 [4,1,2,3] 2
def a9 : Tr := Tr.leaf [0,7,8,9,3,11,6] 0 [4,1,2,5,12] 0
def a10 : Tr := Tr.leaf [0,7,9,3,11,6] 0 [4,1,2,5,12] 0
def a11 : Tr := Tr.leaf [0,7,10,3,11,6] 0 [4,1,2,5,12] 0
def a12 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,1,2,3] 2
def a13 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3] 2
def a14 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3] 2
def a15 : Tr := Tr.leaf [0,7,1,8,9,3,11,6] 0 [4,2,5,12] 0
def a16 : Tr := Tr.leaf [0,7,1,8,9,10] 0 [4,3,2] 1
def a17 : Tr := Tr.leaf [0,7,1,8,9,10] 2 [4,3,2] 1
def a18 : Tr := Tr.leaf [0,7] 0 [4,3,2] 1
def a19 : Tr := Tr.leaf [0,7,1,2] 0 [4,3,5,12] 0
def a20 : Tr := Tr.leaf [0,7,1,2] 2 [4,3,5,12] 0
def a21 : Tr := Tr.leaf [0,13,1,2,5,12] 0 [4,3,11,6,7] 1
def a22 : Tr := Tr.leaf [0,13,1,2,5,12] 2 [4,3,11,6,7] 1
def a23 : Tr := Tr.leaf [0,13,1,2,5,12] 3 [4,3,11,6,7] 1
def a24 : Tr := Tr.leaf [0,13,1,8,9,3,5,12] 5 [4,6,7,2] 0
def a25 : Tr := Tr.leaf [0,13,1,2,5,12] 4 [4,3,11,6,7] 1
def a26 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,1,8,9,10] 0
def a27 : Tr := Tr.leaf [0,7,1,8,9,3,5,12] 1 [4,6,2] 0
def a28 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,3,11,6] 1
def a29 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6] 0
def a30 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,5] 1
def a31 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,8,9,10] 0
def a32 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,9,10] 0
def a33 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,10] 0
def a34 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,11,5] 1
def a35 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,12] 0
def a36 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 0
def a37 : Tr := Tr.leaf [0,13,1,2,5,12,8] 3 [4,3,11,6,7] 1
def a38 : Tr := Tr.leaf [0,13,1,2,5,12,9,10] 3 [4,3,11,6,7] 1
def a39 : Tr := Tr.leaf [0,13,1,2,5,12,10] 3 [4,3,11,6,7] 1
def a40 : Tr := Tr.leaf [0,13,1,8,9,3,5,12,11] 6 [4,6,7,2] 0
def a41 : Tr := Tr.leaf [0,13,1,2,5,12] 1 [4,3,11,6,7] 1
def a42 : Tr := Tr.leaf [0,7,1,2,6] 0 [4,3,5,12] 0
def a43 : Tr := Tr.leaf [0,7,1,2] 1 [4,3,5,12] 0
def a44 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,3,5,12] 0
def a45 : Tr := Tr.leaf [0,7,1,2,9,10] 3 [4,3,5,12] 0
def a46 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,3,5,12] 0
def a47 : Tr := Tr.leaf [0,7,1,2,11] 3 [4,3,5,12] 0
def a48 : Tr := Tr.leaf [0,13,1,2,5] 0 [4,3,11,6,7] 1
def a49 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,3,5,1,8,9] 1
def a50 : Tr := Tr.leaf [0,13,1,2,5] 3 [4,3,11,6,7] 1
def a51 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5] 1
def a52 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5] 0
def a53 : Tr := Tr.leaf [0,13,1,2,12,6] 0 [4,3,5,7] 1
def a54 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5,8,9] 1
def a55 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5,9] 1
def a56 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5,10] 1
def a57 : Tr := Tr.leaf [0,7,1,2,12,6] 0 [4,3,5,11] 2
def a58 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,3,5,13,1,8,9] 1
def a59 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,3,5,12] 0
def a60 : Tr := Tr.leaf [0,7,5,6] 0 [4,3,2] 1
def a61 : Tr := Tr.leaf [0,7,6] 0 [4,3,2] 1
def a62 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,8,9,10] 0
def a63 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,9,10] 0
def a64 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,10] 0
def a65 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,3,2] 1
def a66 : Tr := Tr.leaf [0,7,12,6] 0 [4,3,2] 1
def a67 : Tr := Tr.leaf [0,7,13] 1 [4,3,2] 1
def a68 : Tr := Tr.leaf [0,7,1,8,9,10,5,6] 0 [4,3,2] 1
def a69 : Tr := Tr.leaf [0,7,1,8,9,10,6] 0 [4,3,2] 1
def a70 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,3,2] 1
def a71 : Tr := Tr.leaf [0,7,1,8,9,10] 3 [4,3,2] 1
def a72 : Tr := Tr.leaf [0,7,1,8,9,10] 4 [4,3,2] 1
def a73 : Tr := Tr.leaf [0,7,1,8,9,10,11,5,6] 0 [4,3,2] 1
def a74 : Tr := Tr.leaf [0,7,1,8,9,10,12,6] 0 [4,3,2] 1
def a75 : Tr := Tr.leaf [0,7,1,8,9,10,13] 2 [4,3,2] 1
def a76 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,5,12] 0
def a77 : Tr := Tr.leaf [0,13,1,8,9,3,11,6] 0 [4,7,2,5,12] 0
def a78 : Tr := Tr.leaf [0,7,1] 0 [4,8,2,3] 2
def a79 : Tr := Tr.leaf [0,7,1,3,11,6] 0 [4,8,2,5,12] 0
def a80 : Tr := Tr.leaf [0,7] 0 [4,8,2,3] 2
def a81 : Tr := Tr.leaf [0,7,3,11,6] 0 [4,8,2,5,12] 0
def a82 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2,3] 2
def a83 : Tr := Tr.leaf [0,7,6] 0 [4,8,2,3] 2
def a84 : Tr := Tr.leaf [0,13,1,8,9,10] 0 [4,6,7,2,3] 3
def a85 : Tr := Tr.leaf [0,7,2,3] 2 [4,8,9,10,1] 0
def a86 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10] 0
def a87 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10,5,12] 0
def a88 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,8,9,10] 1
def a89 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,8,9,10] 2
def a90 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10] 1
def a91 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10] 2
def a92 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10,11,5,12] 0
def a93 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,8,9,10,12] 0
def a94 : Tr := Tr.leaf [0,7,2,3] 2 [4,8,9,10,13,1] 0
def a95 : Tr := Tr.leaf [0,7,9,3,11,6] 0 [4,8,2,5,12] 0
def a96 : Tr := Tr.leaf [0,7,10,3,11,6] 0 [4,8,2,5,12] 0
def a97 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,8,2,3] 2
def a98 : Tr := Tr.leaf [0,7,12,6] 0 [4,8,2,3] 2
def a99 : Tr := Tr.leaf [0,7,13] 1 [4,8,2,3] 2
def a100 : Tr := Tr.leaf [0,7,1,5,6] 0 [4,8,2,3] 2
def a101 : Tr := Tr.leaf [0,7,1,6] 0 [4,8,2,3] 2
def a102 : Tr := Tr.leaf [0,7,1] 1 [4,8,2,3] 2
def a103 : Tr := Tr.leaf [0,7,1,9,3,11,6] 0 [4,8,2,5,12] 0
def a104 : Tr := Tr.leaf [0,7,1,10,3,11,6] 0 [4,8,2,5,12] 0
def a105 : Tr := Tr.leaf [0,7,1,11,5,6] 0 [4,8,2,3] 2
def a106 : Tr := Tr.leaf [0,7,1,12,6] 0 [4,8,2,3] 2
def a107 : Tr := Tr.leaf [0,7,1,13] 2 [4,8,2,3] 2
def a108 : Tr := Tr.leaf [0,7,1,8] 0 [4,9,3,2] 2
def a109 : Tr := Tr.leaf [0,7,1,8] 2 [4,9,3,2] 2
def a110 : Tr := Tr.leaf [0,7,1,8,3,11,6] 0 [4,9,10,2,5,12] 0
def a111 : Tr := Tr.leaf [0,7] 0 [4,9,3,2] 2
def a112 : Tr := Tr.leaf [0,7,3,11,6] 0 [4,9,10,2,5,12] 0
def a113 : Tr := Tr.leaf [0,7,5,6] 0 [4,9,3,2] 2
def a114 : Tr := Tr.leaf [0,7,6] 0 [4,9,3,2] 2
def a115 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,8] 0
def a116 : Tr := Tr.leaf [0,7,2,3] 2 [4,9,10,1,8] 0
def a117 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10] 0
def a118 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10,5,12] 0
def a119 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,9,10] 1
def a120 : Tr := Tr.leaf [0,13,1,2,3] 3 [4,6,7,9,10] 2
def a121 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10,8] 0
def a122 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10] 1
def a123 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10,11,5,12] 0
def a124 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10,12] 0
def a125 : Tr := Tr.leaf [0,7,2,3] 2 [4,9,10,13,1,8] 0
def a126 : Tr := Tr.leaf [0,7,10] 0 [4,9,3,2] 2
def a127 : Tr := Tr.leaf [0,7,10,6] 0 [4,9,3,2] 2
def a128 : Tr := Tr.leaf [0,7,10] 1 [4,9,3,2] 2
def a129 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,9,3,2] 2
def a130 : Tr := Tr.leaf [0,7,12,6] 0 [4,9,3,2] 2
def a131 : Tr := Tr.leaf [0,7,13] 1 [4,9,3,2] 2
def a132 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,9,3,2] 2
def a133 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,9,3,2] 2
def a134 : Tr := Tr.leaf [0,7,1,8] 1 [4,9,3,2] 2
def a135 : Tr := Tr.leaf [0,7,1,8,10] 0 [4,9,3,2] 2
def a136 : Tr := Tr.leaf [0,7,1,8,10] 2 [4,9,3,2] 2
def a137 : Tr := Tr.leaf [0,7,1,8,10,6] 0 [4,9,3,2] 2
def a138 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,9,3,2] 2
def a139 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,9,10,8] 1
def a140 : Tr := Tr.leaf [0,7,1,8,10,13] 2 [4,9,3,2] 2
def a141 : Tr := Tr.leaf [0,7,1,8,11,5,6] 0 [4,9,3,2] 2
def a142 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,9,3,2] 2
def a143 : Tr := Tr.leaf [0,7,1,8,13] 2 [4,9,3,2] 2
def a144 : Tr := Tr.leaf [0,7,1,8,9,3,11,6] 0 [4,10,2,5,12] 0
def a145 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,11,5,12] 0
def a146 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,12] 0
def a147 : Tr := Tr.leaf [0,7] 0 [4,13,1,2,3] 3
def a148 : Tr := Tr.leaf [0,7,3,11,6] 0 [4,13,1,2,5,12] 0
def a149 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,3] 3
def a150 : Tr := Tr.leaf [0,7,6] 0 [4,13,1,2,3] 3
def a151 : Tr := Tr.leaf [0,7,8,9,3,11,6] 0 [4,13,1,2,5,12] 0
def a152 : Tr := Tr.leaf [0,7,9,3,11,6] 0 [4,13,1,2,5,12] 0
def a153 : Tr := Tr.leaf [0,7,10,3,11,6] 0 [4,13,1,2,5,12] 0
def a154 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,13,1,2,3] 3
def a155 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3] 3
def a156 : Tr := Tr.leaf [0,1,2,3] 2 [4,6,7,13] 2
def a157 : Tr := Tr.leaf [0,2,3] 1 [4,6,7,13] 2
def a158 : Tr := Tr.leaf [0,3,2] 1 [4,6,7,13] 2
def a159 : Tr := Tr.leaf [0,7,13] 1 [4,6,1,2,3] 3
def a160 : Tr := Tr.leaf [0,7,13] 1 [4,6,2,3] 2
def a161 : Tr := Tr.leaf [0,7,13] 1 [4,6,3,2] 2
def a162 : Tr := Tr.leaf [0,7,13] 1 [4,6,8,2,3] 3
def a163 : Tr := Tr.leaf [0,7,13] 1 [4,6,9,3,2] 3
def a164 : Tr := Tr.leaf [0,7,13] 1 [4,6,10,2,3] 3
def a165 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 3
def a166 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10,5] 1
def a167 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 1
def a168 : Tr := Tr.leaf [0,13,1,8,9] 0 [4,6,7,2,3] 3
def a169 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9] 3
def a170 : Tr := Tr.leaf [0,13] 0 [4,6,7,1,2,3] 4
def a171 : Tr := Tr.leaf [0,7,1,8,9,3,11,6] 0 [4,13,2,5,12] 0
def a172 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,6,13,3,2] 3
def a173 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,13] 0
def a174 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,13,5] 1
def a175 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,13] 1
def a176 : Tr := Tr.leaf [0,7,1] 0 [4,6,13,8,2,3] 4
def a177 : Tr := Tr.leaf [0,7,1,3,11,6] 0 [4,13,8,2,5,12] 0
def a178 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1] 0
def a179 : Tr := Tr.leaf [0,7,1,5,6] 0 [4,13,8,2,3] 3
def a180 : Tr := Tr.leaf [0,7,1,6] 0 [4,13,8,2,3] 3
def a181 : Tr := Tr.leaf [0,7,1] 1 [4,6,13,8,2,3] 4
def a182 : Tr := Tr.leaf [0,7,1,9,3,11,6] 0 [4,13,8,2,5,12] 0
def a183 : Tr := Tr.leaf [0,7,1,10,3,11,6] 0 [4,13,8,2,5,12] 0
def a184 : Tr := Tr.leaf [0,7,1,11,5,6] 0 [4,13,8,2,3] 3
def a185 : Tr := Tr.leaf [0,7,1,12,6] 0 [4,13,8,2,3] 3
def a186 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1] 2
def a187 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,13,9,2,3] 4
def a188 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,13,9,2,3] 4
def a189 : Tr := Tr.leaf [0,7,1,8,3,11,6] 0 [4,13,9,2,5,12] 0
def a190 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8] 0
def a191 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,13,9,2,3] 3
def a192 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,13,9,2,3] 3
def a193 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,13,9,2,3] 4
def a194 : Tr := Tr.leaf [0,7,1,8,10,3,11,6] 0 [4,13,9,2,5,12] 0
def a195 : Tr := Tr.leaf [0,7,1,8,11,5,6] 0 [4,13,9,2,3] 3
def a196 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,13,9,2,3] 3
def a197 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8] 2
def a198 : Tr := Tr.leaf [0,7,1,8,9,3,11,6] 0 [4,13,10,2,5,12] 0
def a199 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,13,11,5] 1
def a200 : Tr := Tr.leaf [0,7,1,2,3] 3 [4,6,13,12] 0
def a201 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9] 0
def a202 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,5] 1
def a203 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9] 1
def a204 : Tr := Tr.leaf [0,7,1,8,9] 1 [4,6,13,3,2] 3
def a205 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,13,9,3,2] 4
def a206 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,13,9,3,2] 4
def a207 : Tr := Tr.leaf [0,7,1,8,3,11,6] 0 [4,13,9,10,2,5,12] 0
def a208 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,13,9,3,2] 3
def a209 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,13,9,3,2] 3
def a210 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,13,9,3,2] 4
def a211 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,6,13,9,3,2] 4
def a212 : Tr := Tr.leaf [0,7,1,8,11,5,6] 0 [4,13,9,3,2] 3
def a213 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,13,9,3,2] 3
def a214 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9] 4
def a215 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,11,5] 1
def a216 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,12] 0
def a217 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9] 2
def a218 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 4
def a219 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 5
def a220 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10,11,5] 1
def a221 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10,12] 0
def a222 : Tr := Tr.leaf [0,7,2,3] 2 [4,6,13,1,8,9,10] 2
def a223 : Tr := Tr.leaf [0,5,6] 0 [4,13,1,2,3] 3
def a224 : Tr := Tr.leaf [0,6] 0 [4,13,1,2,3] 3
def a225 : Tr := Tr.leaf [0,8,2,3] 2 [4,6,7,13] 2
def a226 : Tr := Tr.leaf [0,9,3,2] 2 [4,6,7,13] 2
def a227 : Tr := Tr.leaf [0,10,2,3] 2 [4,6,7,13] 2
def a228 : Tr := Tr.leaf [0,11,2,3] 2 [4,6,7,13] 2
def a229 : Tr := Tr.leaf [0,12,6] 0 [4,13,1,2,3] 3
def a230 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,1,8,9,3] 0
def a231 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,3] 0
def a232 : Tr := Tr.leaf [0,7,1,2,3,11] 3 [4,5,12] 0
def a233 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,8,9,3] 0
def a234 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,9,3] 0
def a235 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,10,3] 0
def a236 : Tr := Tr.leaf [0,7,1,2] 0 [4,11,5,12] 0
def a237 : Tr := Tr.leaf [0,7,1,2] 2 [4,11,5,12] 0
def a238 : Tr := Tr.leaf [0,7,1,8,9,3,5,6] 0 [4,11,2] 0
def a239 : Tr := Tr.leaf [0,7,1,2,6] 0 [4,11,5,12] 0
def a240 : Tr := Tr.leaf [0,7,1,2] 1 [4,11,5,12] 0
def a241 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,11,5,12] 0
def a242 : Tr := Tr.leaf [0,7,1,2,9,10] 3 [4,11,5,12] 0
def a243 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,11,5,12] 0
def a244 : Tr := Tr.leaf [0,7,1,8,9,3,5,6] 0 [4,11,2] 1
def a245 : Tr := Tr.leaf [0,7,1,8,9,3,5,6] 0 [4,11,2,12] 0
def a246 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,11,5,12] 0
def a247 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,12] 0
def a248 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,13,1,8,9,3] 0
def a249 : Tr := Tr.leaf [0,7] 0 [4,1,2,3,5,12] 0
def a250 : Tr := Tr.leaf [0,7,3,6] 0 [4,1,2,5,12] 0
def a251 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7] 0
def a252 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,3,11] 2
def a253 : Tr := Tr.leaf [0,7,6] 0 [4,1,2,3,5,12] 0
def a254 : Tr := Tr.leaf [0,7,8,9,3,6] 0 [4,1,2,5,12] 0
def a255 : Tr := Tr.leaf [0,7,9,3,6] 0 [4,1,2,5,12] 0
def a256 : Tr := Tr.leaf [0,7,10,3,6] 0 [4,1,2,5,12] 0
def a257 : Tr := Tr.leaf [0,7,11,6] 0 [4,1,2,3,5,12] 0
def a258 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,11] 2
def a259 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3,5,12] 0
def a260 : Tr := Tr.leaf [0,7,1,8,9,3,6] 0 [4,2,5,12] 0
def a261 : Tr := Tr.leaf [0,7,1,8,9,10] 0 [4,3,5,12] 0
def a262 : Tr := Tr.leaf [0,7,1,8,9,10] 2 [4,3,5,12] 0
def a263 : Tr := Tr.leaf [0,7] 0 [4,3,5,12] 0
def a264 : Tr := Tr.leaf [0,13,1,2,5,12] 0 [4,3,6,7] 1
def a265 : Tr := Tr.leaf [0,13,1,2,5,12] 2 [4,3,6,7] 1
def a266 : Tr := Tr.leaf [0,13,1,2,5,12] 3 [4,3,6,7] 1
def a267 : Tr := Tr.leaf [0,13,1,2,5,12] 4 [4,3,6,7] 1
def a268 : Tr := Tr.leaf [0,7,2,3,5,12] 1 [4,6,1,8,9,10] 0
def a269 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,3,6] 1
def a270 : Tr := Tr.leaf [0,7,1,2,3,5,12] 1 [4,6] 0
def a271 : Tr := Tr.leaf [0,7,1,2,3,11] 3 [4,6,5] 1
def a272 : Tr := Tr.leaf [0,7,1,2,3,5,12] 1 [4,6,8,9,10] 0
def a273 : Tr := Tr.leaf [0,7,1,2,3,5,12] 1 [4,6,9,10] 0
def a274 : Tr := Tr.leaf [0,7,1,2,3,5,12] 1 [4,6,10] 0
def a275 : Tr := Tr.leaf [0,7,1,2,3,5,12] 1 [4,6,11] 1
def a276 : Tr := Tr.leaf [0,7,1,2,3,11] 3 [4,6,12] 0
def a277 : Tr := Tr.leaf [0,7,2,3,5,12] 1 [4,6,13,1,8,9,10] 0
def a278 : Tr := Tr.leaf [0,13,1,2,5,12,8] 3 [4,3,6,7] 1
def a279 : Tr := Tr.leaf [0,13,1,2,5,12,9,10] 3 [4,3,6,7] 1
def a280 : Tr := Tr.leaf [0,13,1,2,5,12,10] 3 [4,3,6,7] 1
def a281 : Tr := Tr.leaf [0,13,1,2,5,12,11] 3 [4,3,6,7] 1
def a282 : Tr := Tr.leaf [0,13,1,2,5,12] 1 [4,3,6,7] 1
def a283 : Tr := Tr.leaf [0,13,1,2,5] 0 [4,3,6,7] 1
def a284 : Tr := Tr.leaf [0,13,1,2,5] 3 [4,3,6,7] 1
def a285 : Tr := Tr.leaf [0,7,5,6] 0 [4,3,11,2] 1
def a286 : Tr := Tr.leaf [0,7,6] 0 [4,3,5,12] 0
def a287 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,8,9,10] 0
def a288 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,9,10] 0
def a289 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,10] 0
def a290 : Tr := Tr.leaf [0,7,11,6] 0 [4,3,5,12] 0
def a291 : Tr := Tr.leaf [0,7,12,6] 0 [4,3,11,2] 1
def a292 : Tr := Tr.leaf [0,7,13] 1 [4,3,5,12] 0
def a293 : Tr := Tr.leaf [0,7,1,8,9,10,5,6] 0 [4,3,11,2] 1
def a294 : Tr := Tr.leaf [0,7,1,8,9,10,6] 0 [4,3,5,12] 0
def a295 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,3,5,12] 0
def a296 : Tr := Tr.leaf [0,7,1,8,9,10] 3 [4,3,5,12] 0
def a297 : Tr := Tr.leaf [0,7,1,8,9,10] 4 [4,3,5,12] 0
def a298 : Tr := Tr.leaf [0,7,1,8,9,10,11,6] 0 [4,3,5,12] 0
def a299 : Tr := Tr.leaf [0,7,1,8,9,10,12,6] 0 [4,3,11,2] 1
def a300 : Tr := Tr.leaf [0,7,1,8,9,10,13] 2 [4,3,5,12] 0
def a301 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,5,12] 0
def a302 : Tr := Tr.leaf [0,13,1,8,9,3,6] 0 [4,7,2,5,12] 0
def a303 : Tr := Tr.leaf [0,7,1] 0 [4,8,2,3,5,12] 0
def a304 : Tr := Tr.leaf [0,7,1,3,6] 0 [4,8,2,5,12] 0
def a305 : Tr := Tr.leaf [0,7] 0 [4,8,2,3,5,12] 0
def a306 : Tr := Tr.leaf [0,7,3,6] 0 [4,8,2,5,12] 0
def a307 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2,3,11] 2
def a308 : Tr := Tr.leaf [0,7,6] 0 [4,8,2,3,5,12] 0
def a309 : Tr := Tr.leaf [0,13,1,8,9,10] 0 [4,6,7,2,3,5] 1
def a310 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,8,9,10,1] 0
def a311 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,8,9,10] 0
def a312 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,8,9,10,5,12] 0
def a313 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,8,9,10] 1
def a314 : Tr := Tr.leaf [0,13,1,2,3,5,6] 0 [4,8,9,10,7] 1
def a315 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,8,9,10] 1
def a316 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,8,9,10] 2
def a317 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,8,9,10,11,5,12] 0
def a318 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,8,9,10,12] 0
def a319 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,8,9,10,13,1] 0
def a320 : Tr := Tr.leaf [0,7,9,3,6] 0 [4,8,2,5,12] 0
def a321 : Tr := Tr.leaf [0,7,10,3,6] 0 [4,8,2,5,12] 0
def a322 : Tr := Tr.leaf [0,7,11,6] 0 [4,8,2,3,5,12] 0
def a323 : Tr := Tr.leaf [0,7,12,6] 0 [4,8,2,3,11] 2
def a324 : Tr := Tr.leaf [0,7,13] 1 [4,8,2,3,5,12] 0
def a325 : Tr := Tr.leaf [0,7,1,5,6] 0 [4,8,2,3,11] 2
def a326 : Tr := Tr.leaf [0,7,1,6] 0 [4,8,2,3,5,12] 0
def a327 : Tr := Tr.leaf [0,7,1] 1 [4,8,2,3,5,12] 0
def a328 : Tr := Tr.leaf [0,7,1,9,3,6] 0 [4,8,2,5,12] 0
def a329 : Tr := Tr.leaf [0,7,1,10,3,6] 0 [4,8,2,5,12] 0
def a330 : Tr := Tr.leaf [0,7,1,11,6] 0 [4,8,2,3,5,12] 0
def a331 : Tr := Tr.leaf [0,7,1,12,6] 0 [4,8,2,3,11] 2
def a332 : Tr := Tr.leaf [0,7,1,13] 2 [4,8,2,3,5,12] 0
def a333 : Tr := Tr.leaf [0,7,1,8] 0 [4,9,3,5,12] 0
def a334 : Tr := Tr.leaf [0,7,1,8] 2 [4,9,3,5,12] 0
def a335 : Tr := Tr.leaf [0,7,1,8,3,6] 0 [4,9,10,2,5,12] 0
def a336 : Tr := Tr.leaf [0,7] 0 [4,9,3,5,12] 0
def a337 : Tr := Tr.leaf [0,7,3,6] 0 [4,9,10,2,5,12] 0
def a338 : Tr := Tr.leaf [0,7,5,6] 0 [4,9,3,11,2] 2
def a339 : Tr := Tr.leaf [0,7,6] 0 [4,9,3,5,12] 0
def a340 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,8] 0
def a341 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,9,10,1,8] 0
def a342 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,9,10] 0
def a343 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,9,10,5,12] 0
def a344 : Tr := Tr.leaf [0,13,1,2,3,11] 3 [4,6,7,9,10] 1
def a345 : Tr := Tr.leaf [0,13,1,2,3,5,6] 0 [4,9,10,7] 1
def a346 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,9,10,8] 0
def a347 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,9,10] 1
def a348 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,9,10,11,5,12] 0
def a349 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,9,10,12] 0
def a350 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,9,10,13,1,8] 0
def a351 : Tr := Tr.leaf [0,7,10] 0 [4,9,3,5,12] 0
def a352 : Tr := Tr.leaf [0,7,10,6] 0 [4,9,3,5,12] 0
def a353 : Tr := Tr.leaf [0,7,10] 1 [4,9,3,5,12] 0
def a354 : Tr := Tr.leaf [0,7,11,6] 0 [4,9,3,5,12] 0
def a355 : Tr := Tr.leaf [0,7,12,6] 0 [4,9,3,11,2] 2
def a356 : Tr := Tr.leaf [0,7,13] 1 [4,9,3,5,12] 0
def a357 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,9,3,11,2] 2
def a358 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,9,3,5,12] 0
def a359 : Tr := Tr.leaf [0,7,1,8] 1 [4,9,3,5,12] 0
def a360 : Tr := Tr.leaf [0,7,1,8,10] 0 [4,9,3,5,12] 0
def a361 : Tr := Tr.leaf [0,7,1,8,10] 2 [4,9,3,5,12] 0
def a362 : Tr := Tr.leaf [0,7,1,8,10,6] 0 [4,9,3,5,12] 0
def a363 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,9,3,5,12] 0
def a364 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,9,10,8] 1
def a365 : Tr := Tr.leaf [0,7,1,8,10,13] 2 [4,9,3,5,12] 0
def a366 : Tr := Tr.leaf [0,7,1,8,11,6] 0 [4,9,3,5,12] 0
def a367 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,9,3,11,2] 2
def a368 : Tr := Tr.leaf [0,7,1,8,13] 2 [4,9,3,5,12] 0
def a369 : Tr := Tr.leaf [0,7,1,8,9,3,6] 0 [4,10,2,5,12] 0
def a370 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,11,5,12] 0
def a371 : Tr := Tr.leaf [0,7] 0 [4,13,1,2,3,5,12] 0
def a372 : Tr := Tr.leaf [0,7,3,6] 0 [4,13,1,2,5,12] 0
def a373 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,3,11] 3
def a374 : Tr := Tr.leaf [0,7,6] 0 [4,13,1,2,3,5,12] 0
def a375 : Tr := Tr.leaf [0,7,8,9,3,6] 0 [4,13,1,2,5,12] 0
def a376 : Tr := Tr.leaf [0,7,9,3,6] 0 [4,13,1,2,5,12] 0
def a377 : Tr := Tr.leaf [0,7,10,3,6] 0 [4,13,1,2,5,12] 0
def a378 : Tr := Tr.leaf [0,7,11,6] 0 [4,13,1,2,3,5,12] 0
def a379 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,11] 3
def a380 : Tr := Tr.leaf [0,1,2,3,5,6] 0 [4,13,7] 1
def a381 : Tr := Tr.leaf [0,2,3,5,6] 0 [4,13,7] 1
def a382 : Tr := Tr.leaf [0,3,5,6] 0 [4,13,7] 1
def a383 : Tr := Tr.leaf [0,7,13] 1 [4,6,1,2,3,5] 1
def a384 : Tr := Tr.leaf [0,7,13] 1 [4,6,2,3,5] 1
def a385 : Tr := Tr.leaf [0,7,13] 1 [4,6,3,5] 1
def a386 : Tr := Tr.leaf [0,7,1,2,3,11] 3 [4,6] 0
def a387 : Tr := Tr.leaf [0,7,13] 1 [4,6,8,2,3,5] 1
def a388 : Tr := Tr.leaf [0,7,13] 1 [4,6,9,3,5] 1
def a389 : Tr := Tr.leaf [0,7,13] 1 [4,6,10,2,3,5] 1
def a390 : Tr := Tr.leaf [0,7,13] 1 [4,6,11,2,3,5] 1
def a391 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10] 2
def a392 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10] 0
def a393 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,8,9,10,5,12] 0
def a394 : Tr := Tr.leaf [0,7,2,3,11] 2 [4,6,13,1,8,9,10] 1
def a395 : Tr := Tr.leaf [0,13,1,8,9] 0 [4,6,7,2,3,5] 1
def a396 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9] 2
def a397 : Tr := Tr.leaf [0,13] 0 [4,6,7,1,2,3,5] 1
def a398 : Tr := Tr.leaf [0,7,1,8,9,3,6] 0 [4,13,2,5,12] 0
def a399 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,6,13,3,5] 1
def a400 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,13] 0
def a401 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,13,5,12] 0
def a402 : Tr := Tr.leaf [0,7,1,2,3,11] 3 [4,6,13] 1
def a403 : Tr := Tr.leaf [0,7,1] 0 [4,6,13,8,2,3,5] 1
def a404 : Tr := Tr.leaf [0,7,1,3,6] 0 [4,13,8,2,5,12] 0
def a405 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1] 0
def a406 : Tr := Tr.leaf [0,7,1,5,6] 0 [4,13,8,2,3,11] 3
def a407 : Tr := Tr.leaf [0,7,1,6] 0 [4,13,8,2,3,5,12] 0
def a408 : Tr := Tr.leaf [0,7,1] 1 [4,6,13,8,2,3,5] 1
def a409 : Tr := Tr.leaf [0,7,1,9,3,6] 0 [4,13,8,2,5,12] 0
def a410 : Tr := Tr.leaf [0,7,1,10,3,6] 0 [4,13,8,2,5,12] 0
def a411 : Tr := Tr.leaf [0,7,1,11,6] 0 [4,13,8,2,3,5,12] 0
def a412 : Tr := Tr.leaf [0,7,1,12,6] 0 [4,13,8,2,3,11] 3
def a413 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1] 1
def a414 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,13,9,2,3,5] 1
def a415 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,13,9,2,3,5] 1
def a416 : Tr := Tr.leaf [0,7,1,8,3,6] 0 [4,13,9,2,5,12] 0
def a417 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8] 0
def a418 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,13,9,2,3,11] 3
def a419 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,13,9,2,3,5,12] 0
def a420 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,13,9,2,3,5] 1
def a421 : Tr := Tr.leaf [0,7,1,8,10,3,6] 0 [4,13,9,2,5,12] 0
def a422 : Tr := Tr.leaf [0,7,1,8,11,6] 0 [4,13,9,2,3,5,12] 0
def a423 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,13,9,2,3,11] 3
def a424 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8] 1
def a425 : Tr := Tr.leaf [0,7,1,8,9,3,6] 0 [4,13,10,2,5,12] 0
def a426 : Tr := Tr.leaf [0,7,1,2,3,6] 0 [4,13,11,5,12] 0
def a427 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,13,12] 0
def a428 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9] 0
def a429 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,8,9,5,12] 0
def a430 : Tr := Tr.leaf [0,7,2,3,11] 2 [4,6,13,1,8,9] 1
def a431 : Tr := Tr.leaf [0,7,1,8,9] 1 [4,6,13,3,5] 1
def a432 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,13,9,3,5] 1
def a433 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,13,9,3,5] 1
def a434 : Tr := Tr.leaf [0,7,1,8,3,6] 0 [4,13,9,10,2,5,12] 0
def a435 : Tr := Tr.leaf [0,7,1,8,5,6] 0 [4,13,9,3,11,2] 3
def a436 : Tr := Tr.leaf [0,7,1,8,6] 0 [4,13,9,3,5,12] 0
def a437 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,13,9,3,5] 1
def a438 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,6,13,9,3,5] 1
def a439 : Tr := Tr.leaf [0,7,1,8,11,6] 0 [4,13,9,3,5,12] 0
def a440 : Tr := Tr.leaf [0,7,1,8,12,6] 0 [4,13,9,3,11,2] 3
def a441 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9] 3
def a442 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,8,9,11,5,12] 0
def a443 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,12] 0
def a444 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9] 1
def a445 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10] 3
def a446 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10] 4
def a447 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,8,9,10,11,5,12] 0
def a448 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10,12] 0
def a449 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,9,10] 1
def a450 : Tr := Tr.leaf [0,5,6] 0 [4,13,1,2,3,11] 3
def a451 : Tr := Tr.leaf [0,6] 0 [4,13,1,2,3,5,12] 0
def a452 : Tr := Tr.leaf [0,8,2,3,5,6] 0 [4,13,7] 1
def a453 : Tr := Tr.leaf [0,9,3,5,6] 0 [4,13,7] 1
def a454 : Tr := Tr.leaf [0,10,2,3,5,6] 0 [4,13,7] 1
def a455 : Tr := Tr.leaf [0,11,2,3,5,6] 0 [4,13,7] 1
def a456 : Tr := Tr.leaf [0,12,6] 0 [4,13,1,2,3,11] 3
def a457 : Tr := Tr.leaf [0,7,3] 1 [4,1,2,5,12] 0
def a458 : Tr := Tr.leaf [0,7,8,9,3] 1 [4,1,2,5,12] 0
def a459 : Tr := Tr.leaf [0,7,9,3] 1 [4,1,2,5,12] 0
def a460 : Tr := Tr.leaf [0,7,10,3] 1 [4,1,2,5,12] 0
def a461 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,2,5,12] 0
def a462 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7] 1
def a463 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7,8,9] 1
def a464 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7,9] 1
def a465 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7,10] 1
def a466 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,5,12] 0
def a467 : Tr := Tr.leaf [0,7,3] 1 [4,8,2,5,12] 0
def a468 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,7] 1
def a469 : Tr := Tr.leaf [0,7,9,3] 1 [4,8,2,5,12] 0
def a470 : Tr := Tr.leaf [0,7,10,3] 1 [4,8,2,5,12] 0
def a471 : Tr := Tr.leaf [0,7,3] 1 [4,9,10,2,5,12] 0
def a472 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,7,8] 1
def a473 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,7] 1
def a474 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,7,10] 2
def a475 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,10,2,5,12] 0
def a476 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,11,5,12] 0
def a477 : Tr := Tr.leaf [0,1,8,9,3,11,6] 0 [4,13,7,2,5,12] 0
def a478 : Tr := Tr.leaf [0,2,5,6] 0 [4,13,1,8,9,3,7] 2
def a479 : Tr := Tr.leaf [0,3,11,6] 0 [4,13,1,2,5,12] 0
def a480 : Tr := Tr.leaf [0,7,3] 1 [4,13,1,2,5,12] 0
def a481 : Tr := Tr.leaf [0,7,8,9,3] 1 [4,13,1,2,5,12] 0
def a482 : Tr := Tr.leaf [0,7,9,3] 1 [4,13,1,2,5,12] 0
def a483 : Tr := Tr.leaf [0,7,10,3] 1 [4,13,1,2,5,12] 0
def a484 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,6,2,5] 1
def a485 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6] 0
def a486 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,5] 1
def a487 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,6,10,2,5] 1
def a488 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,11,5] 1
def a489 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,12] 0
def a490 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,10,5] 1
def a491 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,10] 1
def a492 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,6,13,2,5] 1
def a493 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,13,5] 1
def a494 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,13] 1
def a495 : Tr := Tr.leaf [0,7,1,3] 1 [4,6,13,8,2,5] 1
def a496 : Tr := Tr.leaf [0,7,1,9,3] 1 [4,6,13,8,2,5] 1
def a497 : Tr := Tr.leaf [0,7,1,10,3] 1 [4,6,13,8,2,5] 1
def a498 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,6,13,9,2,5] 1
def a499 : Tr := Tr.leaf [0,7,1,8,10,3] 1 [4,6,13,9,2,5] 1
def a500 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,6,13,10,2,5] 1
def a501 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,13,11,5] 1
def a502 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,5] 1
def a503 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9] 1
def a504 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,6,13,9,10,2,5] 1
def a505 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,11,5] 1
def a506 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,10,11,5] 1
def a507 : Tr := Tr.leaf [0,5,6] 0 [4,13,1,2,3,7] 2
def a508 : Tr := Tr.leaf [0,8,9,3,11,6] 0 [4,13,1,2,5,12] 0
def a509 : Tr := Tr.leaf [0,9,3,11,6] 0 [4,13,1,2,5,12] 0
def a510 : Tr := Tr.leaf [0,10,2,5,6] 0 [4,13,1,8,9,3,7] 2
def a511 : Tr := Tr.leaf [0,11,2,5,6] 0 [4,13,1,8,9,3,7] 2
def a512 : Tr := Tr.leaf [0,12,6] 0 [4,13,1,2,3,7] 2
def a513 : Tr := Tr.leaf [0,13,1,8,9,3] 3 [4,6,7,2,5] 1
def a514 : Tr := Tr.leaf [0,13,1,8,9,3] 4 [4,6,7,2,5] 1
def a515 : Tr := Tr.leaf [0,13,1,8,9,3,10] 5 [4,6,7,2,5] 1
def a516 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,1,8,9,3,12] 0
def a517 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,3,12] 0
def a518 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,8,9,3,12] 0
def a519 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,9,3,12] 0
def a520 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,10,3,12] 0
def a521 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,13,1,8,9,3,12] 0
def a522 : Tr := Tr.leaf [0,13,1,8,9,3] 1 [4,6,7,2,5] 1
def a523 : Tr := Tr.leaf [0,13,1,8,9,3,11] 5 [4,6,7,2,5] 1
def a524 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,1,8,9,3,11] 0
def a525 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,3,11] 0
def a526 : Tr := Tr.leaf [0,7,1,2,3,11,6] 0 [4,5,12] 0
def a527 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,8,9,3,11] 0
def a528 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,9,3,11] 0
def a529 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,10,3,11] 0
def a530 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,11] 0
def a531 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,13,1,8,9,3,11] 0
def a532 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7] 1
def a533 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7,8,9] 1
def a534 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7,9] 1
def a535 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7,10] 1
def a536 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,11,7] 1
def a537 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,11,7,8] 1
def a538 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,11,7] 1
def a539 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,11,7,10] 2
def a540 : Tr := Tr.leaf [0,2,5,6] 0 [4,13,1,8,9,3,11,7] 2
def a541 : Tr := Tr.leaf [0,7,1,8,9,3,11] 1 [4,6,2,5] 1
def a542 : Tr := Tr.leaf [0,7,1,8,9,3,11] 1 [4,6,10,2,5] 1
def a543 : Tr := Tr.leaf [0,10,2,5,6] 0 [4,13,1,8,9,3,11,7] 2
def a544 : Tr := Tr.leaf [0,11,5,6] 0 [4,13,1,2,3] 3
def a545 : Tr := Tr.leaf [0,13,1,8,9,3,5,6] 0 [4,11,7,2] 0
def a546 : Tr := Tr.leaf [0,13,1,8,9,3,5,6] 0 [4,11,7,2] 1
def a547 : Tr := Tr.leaf [0,13,1,8,9,3,5,6] 0 [4,11,7,2,12] 0
def a548 : Tr := Tr.leaf [0,13] 0 [4,1,2,3,5,6,7] 1
def a549 : Tr := Tr.leaf [0,13,2,5,6] 0 [4,1,8,9,3,11,7] 1
def a550 : Tr := Tr.leaf [0,13,3,6] 0 [4,1,2,5,12] 0
def a551 : Tr := Tr.leaf [0,1,8,9,10] 0 [4,6,7,2,3,5] 1
def a552 : Tr := Tr.leaf [0,1,8,9,10] 1 [4,6,7,2,3,5] 1
def a553 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10] 0
def a554 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,8,9,10,5,12] 0
def a555 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,1,8,9,10,6] 1
def a556 : Tr := Tr.leaf [0,1,8,9,3,11,7] 1 [4,6,2,5] 1
def a557 : Tr := Tr.leaf [0,1,2,5,12] 0 [4,6,3] 1
def a558 : Tr := Tr.leaf [0,1,2,5,12] 1 [4,6,3] 1
def a559 : Tr := Tr.leaf [0,1,2,5,12] 2 [4,6,3] 1
def a560 : Tr := Tr.leaf [0,1,2] 0 [4,6,3,5] 1
def a561 : Tr := Tr.leaf [0,1,2] 1 [4,6,3,5] 1
def a562 : Tr := Tr.leaf [0,1,8,9,3,5,12] 4 [4,6,7,2] 0
def a563 : Tr := Tr.leaf [0,1,8,9,3,5,12] 4 [4,6,7,2] 1
def a564 : Tr := Tr.leaf [0,1,2,7] 1 [4,6,3,5] 1
def a565 : Tr := Tr.leaf [0,1,2,8] 2 [4,6,3,5] 1
def a566 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,3,5] 1
def a567 : Tr := Tr.leaf [0,1,2,10] 2 [4,6,3,5] 1
def a568 : Tr := Tr.leaf [0,1,2,11,7] 1 [4,6,3,5] 1
def a569 : Tr := Tr.leaf [0,1,2,5] 0 [4,6,3] 1
def a570 : Tr := Tr.leaf [0,1,2,5] 1 [4,6,3] 1
def a571 : Tr := Tr.leaf [0,1,2,5] 2 [4,6,3] 1
def a572 : Tr := Tr.leaf [0,1,8,9,3,5] 4 [4,6,7,2,12] 0
def a573 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,1,8,9,3,5] 0
def a574 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,3] 1
def a575 : Tr := Tr.leaf [0,1,2,5,8] 2 [4,6,3] 1
def a576 : Tr := Tr.leaf [0,1,2,5,9,10] 2 [4,6,3] 1
def a577 : Tr := Tr.leaf [0,1,2,5,10] 2 [4,6,3] 1
def a578 : Tr := Tr.leaf [0,1,2,5,11] 3 [4,6,3] 1
def a579 : Tr := Tr.leaf [0,1,2,5,13] 1 [4,6,3] 1
def a580 : Tr := Tr.leaf [0,1,2,13] 1 [4,6,3,5] 1
def a581 : Tr := Tr.leaf [0,1,2,5,12] 3 [4,6,3] 1
def a582 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,3] 1
def a583 : Tr := Tr.leaf [0,1,2,5,12,8] 2 [4,6,3] 1
def a584 : Tr := Tr.leaf [0,1,2,5,12,9,10] 2 [4,6,3] 1
def a585 : Tr := Tr.leaf [0,1,2,5,12,10] 2 [4,6,3] 1
def a586 : Tr := Tr.leaf [0,1,2,5,12,11] 3 [4,6,3] 1
def a587 : Tr := Tr.leaf [0,1,2,5,12,13] 1 [4,6,3] 1
def a588 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6] 0
def a589 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,5] 1
def a590 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9,10] 1
def a591 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9,10] 1
def a592 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,10] 1
def a593 : Tr := Tr.leaf [0,1,2,3,5,12] 0 [4,6,11] 1
def a594 : Tr := Tr.leaf [0,1,2,3,5,12] 1 [4,6,11] 1
def a595 : Tr := Tr.leaf [0,1,2,3,5,12] 2 [4,6,11] 1
def a596 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,11] 1
def a597 : Tr := Tr.leaf [0,1,2,3,5,12] 4 [4,6,11] 1
def a598 : Tr := Tr.leaf [0,1,2,3,5,12,7] 1 [4,6,11] 1
def a599 : Tr := Tr.leaf [0,1,2,3,5,12,8] 2 [4,6,11] 1
def a600 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,11] 1
def a601 : Tr := Tr.leaf [0,1,2,3,5,12,10] 2 [4,6,11] 1
def a602 : Tr := Tr.leaf [0,1,2] 0 [4,6,11,5] 1
def a603 : Tr := Tr.leaf [0,1,2] 1 [4,6,11,5] 1
def a604 : Tr := Tr.leaf [0,1,8,9,3,5,12,11] 5 [4,6,7,2] 0
def a605 : Tr := Tr.leaf [0,1,8,9,3,5,12,11] 5 [4,6,7,2] 1
def a606 : Tr := Tr.leaf [0,1,2,7] 1 [4,6,11,5] 1
def a607 : Tr := Tr.leaf [0,1,2,8] 2 [4,6,11,5] 1
def a608 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,11,5] 1
def a609 : Tr := Tr.leaf [0,1,2,10] 2 [4,6,11,5] 1
def a610 : Tr := Tr.leaf [0,7,2,11,6] 0 [4,1,8,9,3,5,12] 0
def a611 : Tr := Tr.leaf [0,1,2,3,5] 0 [4,6,11] 1
def a612 : Tr := Tr.leaf [0,1,2,3,5] 1 [4,6,11] 1
def a613 : Tr := Tr.leaf [0,1,2,3,5] 2 [4,6,11] 1
def a614 : Tr := Tr.leaf [0,1,2,3,5] 3 [4,6,11] 1
def a615 : Tr := Tr.leaf [0,1,2,3,5,7] 1 [4,6,11] 1
def a616 : Tr := Tr.leaf [0,1,2,3,5,8] 2 [4,6,11] 1
def a617 : Tr := Tr.leaf [0,1,2,3,5,9] 3 [4,6,11] 1
def a618 : Tr := Tr.leaf [0,1,2,3,5,10] 2 [4,6,11] 1
def a619 : Tr := Tr.leaf [0,1,8,9,3,5,11] 5 [4,6,7,2,12] 0
def a620 : Tr := Tr.leaf [0,1,2,3,5,13] 1 [4,6,11] 1
def a621 : Tr := Tr.leaf [0,1,2,13] 1 [4,6,11,5] 1
def a622 : Tr := Tr.leaf [0,1,2,3,5,12,13] 1 [4,6,11] 1
def a623 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,12] 0
def a624 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,13] 0
def a625 : Tr := Tr.leaf [0,1,8,9] 0 [4,6,7,2,3,5] 1
def a626 : Tr := Tr.leaf [0,1,8,9] 1 [4,6,7,2,3,5] 1
def a627 : Tr := Tr.leaf [0,7] 0 [4,1,2,3,5,6] 1
def a628 : Tr := Tr.leaf [0,1,2,3,5,12] 0 [4,6,7] 0
def a629 : Tr := Tr.leaf [0,1,2,3,5,12] 1 [4,6,7] 0
def a630 : Tr := Tr.leaf [0,1,2,3,5,12] 2 [4,6,7] 0
def a631 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7] 0
def a632 : Tr := Tr.leaf [0,1,2,3,5,12] 4 [4,6,7] 0
def a633 : Tr := Tr.leaf [0,7,2,5,12] 1 [4,1,8,9,3,6] 1
def a634 : Tr := Tr.leaf [0,1,2,3,5,12,8] 2 [4,6,7] 0
def a635 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7] 0
def a636 : Tr := Tr.leaf [0,1,2,3,5,12,10] 2 [4,6,7] 0
def a637 : Tr := Tr.leaf [0,1,2,3,5,12,11] 4 [4,6,7] 0
def a638 : Tr := Tr.leaf [0,1,2,3,5,12,13] 1 [4,6,7] 0
def a639 : Tr := Tr.leaf [0,1,2] 0 [4,6,7,5] 1
def a640 : Tr := Tr.leaf [0,1,2] 1 [4,6,7,5] 1
def a641 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2] 0
def a642 : Tr := Tr.leaf [0,7,2,6] 0 [4,1,8,9,3,5,12] 0
def a643 : Tr := Tr.leaf [0,7,2] 1 [4,1,8,9,3,5,6] 1
def a644 : Tr := Tr.leaf [0,1,2,8] 2 [4,6,7,5] 1
def a645 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,5] 1
def a646 : Tr := Tr.leaf [0,1,2,10] 2 [4,6,7,5] 1
def a647 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,12] 0
def a648 : Tr := Tr.leaf [0,1,2,13] 1 [4,6,7,5] 1
def a649 : Tr := Tr.leaf [0,1,2,3,5] 0 [4,6,7,12] 0
def a650 : Tr := Tr.leaf [0,1,2,3,5] 1 [4,6,7,12] 0
def a651 : Tr := Tr.leaf [0,1,2,3,5] 2 [4,6,7,12] 0
def a652 : Tr := Tr.leaf [0,1,2,3,5] 3 [4,6,7,12] 0
def a653 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5] 0
def a654 : Tr := Tr.leaf [0,7,2,5] 1 [4,1,8,9,3,6] 1
def a655 : Tr := Tr.leaf [0,1,2,3,5,8] 2 [4,6,7,12] 0
def a656 : Tr := Tr.leaf [0,1,2,3,5,9] 2 [4,6,7,12] 0
def a657 : Tr := Tr.leaf [0,1,2,3,5,10] 2 [4,6,7,12] 0
def a658 : Tr := Tr.leaf [0,1,2,3,5,11] 4 [4,6,7,12] 0
def a659 : Tr := Tr.leaf [0,1,2,3,5,13] 1 [4,6,7,12] 0
def a660 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3,5,6] 1
def a661 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9] 0
def a662 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,8,9,5,12] 0
def a663 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,1,8,9,6] 1
def a664 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7] 0
def a665 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,5] 1
def a666 : Tr := Tr.leaf [0,1,2,3,5,9] 3 [4,6,7,12] 0
def a667 : Tr := Tr.leaf [0,1,8,9] 2 [4,6,7,2,3,5] 1
def a668 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,8,9,11,5,12] 0
def a669 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,12] 0
def a670 : Tr := Tr.leaf [0,1,8,9,13] 1 [4,6,7,2,3,5] 1
def a671 : Tr := Tr.leaf [0,1,8,9,10,7] 1 [4,6,3,5] 1
def a672 : Tr := Tr.leaf [0,1] 0 [4,6,7,2,3,5] 1
def a673 : Tr := Tr.leaf [0,1,3,11,7] 1 [4,6,8,2,5] 1
def a674 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1] 0
def a675 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,5,12] 0
def a676 : Tr := Tr.leaf [0,7] 0 [4,1,2,3,5,6,8] 2
def a677 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,8,9,3] 1
def a678 : Tr := Tr.leaf [0,1,2,7] 1 [4,6,8,9,3,5] 1
def a679 : Tr := Tr.leaf [0,1,2,11,7] 1 [4,6,8,9,3,5] 1
def a680 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,8,9,3] 1
def a681 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3,5,6,8] 2
def a682 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9] 0
def a683 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9,5] 1
def a684 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9] 1
def a685 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9] 2
def a686 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9,12] 0
def a687 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,8,9,13] 0
def a688 : Tr := Tr.leaf [0,1,7] 1 [4,6,8,2,3,5] 1
def a689 : Tr := Tr.leaf [0,1,9,3,11,7] 1 [4,6,8,2,5] 1
def a690 : Tr := Tr.leaf [0,1,10,3,11,7] 1 [4,6,8,2,5] 1
def a691 : Tr := Tr.leaf [0,1,11,7] 1 [4,6,8,2,3,5] 1
def a692 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,12] 0
def a693 : Tr := Tr.leaf [0,1,13] 1 [4,6,7,2,3,5] 1
def a694 : Tr := Tr.leaf [0,1,8] 0 [4,6,7,2,3,5] 1
def a695 : Tr := Tr.leaf [0,1,8] 1 [4,6,7,2,3,5] 1
def a696 : Tr := Tr.leaf [0,1,8,3,11,7] 1 [4,6,9,10,2,5] 1
def a697 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8] 0
def a698 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,8,5,12] 0
def a699 : Tr := Tr.leaf [0,1,3,11,7] 1 [4,6,9,10,2,5] 1
def a700 : Tr := Tr.leaf [0,1,2,5,12] 0 [4,6,9,3] 1
def a701 : Tr := Tr.leaf [0,1,2,5,12] 1 [4,6,9,3] 1
def a702 : Tr := Tr.leaf [0,1,2,5,12] 2 [4,6,9,3] 1
def a703 : Tr := Tr.leaf [0,7] 0 [4,1,2,3,5,6,9] 2
def a704 : Tr := Tr.leaf [0,1,2,7] 1 [4,6,9,3,5] 1
def a705 : Tr := Tr.leaf [0,1,2,11,7] 1 [4,6,9,3,5] 1
def a706 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7] 1
def a707 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,8] 1
def a708 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,9,10] 2
def a709 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,10] 2
def a710 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,11] 1
def a711 : Tr := Tr.leaf [0,7,12,3,11] 1 [4,1,2,5,6,9] 2
def a712 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,13] 0
def a713 : Tr := Tr.leaf [0,1,2,5,12] 3 [4,6,9,3] 1
def a714 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,9,3] 1
def a715 : Tr := Tr.leaf [0,1,2,5,12,8] 2 [4,6,9,3] 1
def a716 : Tr := Tr.leaf [0,1,2] 0 [4,6,9,3,5] 1
def a717 : Tr := Tr.leaf [0,1,2] 1 [4,6,9,3,5] 1
def a718 : Tr := Tr.leaf [0,1,8,9,3,5,12] 3 [4,6,7,2] 0
def a719 : Tr := Tr.leaf [0,1,8,9,3,5,12] 3 [4,6,7,2] 1
def a720 : Tr := Tr.leaf [0,1,2,8] 2 [4,6,9,3,5] 1
def a721 : Tr := Tr.leaf [0,1,2,5,12,9] 2 [4,6,7,3] 1
def a722 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7] 1
def a723 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7,8] 1
def a724 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7,10] 2
def a725 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7,11] 1
def a726 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,12] 0
def a727 : Tr := Tr.leaf [0,1,2,3,5,12,9] 2 [4,6,7,13] 0
def a728 : Tr := Tr.leaf [0,1,2,10] 2 [4,6,9,3,5] 1
def a729 : Tr := Tr.leaf [0,1,2,5] 0 [4,6,9,3] 1
def a730 : Tr := Tr.leaf [0,1,2,5] 1 [4,6,9,3] 1
def a731 : Tr := Tr.leaf [0,1,2,5] 2 [4,6,9,3] 1
def a732 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,9,3] 1
def a733 : Tr := Tr.leaf [0,1,2,5,8] 2 [4,6,9,3] 1
def a734 : Tr := Tr.leaf [0,1,8,9,3,5] 3 [4,6,7,2,12] 0
def a735 : Tr := Tr.leaf [0,1,2,5,10] 2 [4,6,9,3] 1
def a736 : Tr := Tr.leaf [0,1,2,5,11] 3 [4,6,9,3] 1
def a737 : Tr := Tr.leaf [0,1,2,5,13] 1 [4,6,9,3] 1
def a738 : Tr := Tr.leaf [0,1,2,13] 1 [4,6,9,3,5] 1
def a739 : Tr := Tr.leaf [0,1,2,5,12,10] 2 [4,6,9,3] 1
def a740 : Tr := Tr.leaf [0,1,2,5,12,11] 3 [4,6,9,3] 1
def a741 : Tr := Tr.leaf [0,1,2,5,12,13] 1 [4,6,9,3] 1
def a742 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9] 0
def a743 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9,5] 1
def a744 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9] 1
def a745 : Tr := Tr.leaf [0,7] 0 [4,1,2,3,5,6,9] 3
def a746 : Tr := Tr.leaf [0,1,2,3,5,12] 3 [4,6,7,9] 2
def a747 : Tr := Tr.leaf [0,7,12,3,11] 1 [4,1,2,5,6,9,10] 2
def a748 : Tr := Tr.leaf [0,1,2,5,12,9,10] 2 [4,6,7,3] 1
def a749 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7] 1
def a750 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7,8] 1
def a751 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7,10] 2
def a752 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7,11] 1
def a753 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,12] 0
def a754 : Tr := Tr.leaf [0,1,2,3,5,12,9] 3 [4,6,7,13] 0
def a755 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9,8] 1
def a756 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9,12] 0
def a757 : Tr := Tr.leaf [0,1,2,3,11,7] 1 [4,6,9,13] 0
def a758 : Tr := Tr.leaf [0,1,7] 1 [4,6,9,3,5] 1
def a759 : Tr := Tr.leaf [0,1,10,7] 1 [4,6,9,3,5] 1
def a760 : Tr := Tr.leaf [0,1,11,7] 1 [4,6,9,3,5] 1
def a761 : Tr := Tr.leaf [0,1,8,7] 1 [4,6,9,3,5] 1
def a762 : Tr := Tr.leaf [0,1,8,10,7] 1 [4,6,9,3,5] 1
def a763 : Tr := Tr.leaf [0,1,8,11,7] 1 [4,6,9,3,5] 1
def a764 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,12] 0
def a765 : Tr := Tr.leaf [0,1,8,13] 1 [4,6,7,2,3,5] 1
def a766 : Tr := Tr.leaf [0,1,8,9,3,11,7] 1 [4,6,10,2,5] 1
def a767 : Tr := Tr.leaf [0,1,8,9,10,7] 1 [4,6,11,5] 1
def a768 : Tr := Tr.leaf [0,1,8,9,10] 2 [4,6,7,2,3,5] 1
def a769 : Tr := Tr.leaf [0,1,8,9,10] 3 [4,6,7,2,3,5] 1
def a770 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,1,8,9,10,11,5,12] 0
def a771 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10,12] 0
def a772 : Tr := Tr.leaf [0,1,8,9,10,13] 1 [4,6,7,2,3,5] 1
def a773 : Tr := Tr.leaf [0,2,5,6] 0 [4,1,8,9,3,11,7] 1
def a774 : Tr := Tr.leaf [0,3,6] 0 [4,1,2,5,12] 0
def a775 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10] 1
def a776 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,3] 1
def a777 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,3] 1
def a778 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,3] 1
def a779 : Tr := Tr.leaf [0,7,1,2] 0 [4,6,3,5] 1
def a780 : Tr := Tr.leaf [0,7,1,2] 2 [4,6,3,5] 1
def a781 : Tr := Tr.leaf [0,7,2,6] 0 [4,1,8,9,3,5,12] 4
def a782 : Tr := Tr.leaf [0,7,1,2] 1 [4,6,3,5] 1
def a783 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,6,3,5] 1
def a784 : Tr := Tr.leaf [0,7,1,2,9,10] 3 [4,6,3,5] 1
def a785 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,6,3,5] 1
def a786 : Tr := Tr.leaf [0,7,1,2,11] 1 [4,6,3,5] 1
def a787 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,3] 1
def a788 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,3] 1
def a789 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,3] 1
def a790 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,1,8,9,3,5] 4
def a791 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,3] 1
def a792 : Tr := Tr.leaf [0,7,1,2,5,8] 3 [4,6,3] 1
def a793 : Tr := Tr.leaf [0,7,1,2,5,9,10] 3 [4,6,3] 1
def a794 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,3] 1
def a795 : Tr := Tr.leaf [0,7,1,2,5,11] 4 [4,6,3] 1
def a796 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,3] 1
def a797 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,6,3,5] 1
def a798 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,3] 1
def a799 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,3] 1
def a800 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,6,3] 1
def a801 : Tr := Tr.leaf [0,7,1,2,5,12,9,10] 3 [4,6,3] 1
def a802 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,3] 1
def a803 : Tr := Tr.leaf [0,7,1,2,5,12,11] 4 [4,6,3] 1
def a804 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,3] 1
def a805 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6] 0
def a806 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,5] 1
def a807 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9,10] 1
def a808 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,10] 1
def a809 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,10] 1
def a810 : Tr := Tr.leaf [0,7,1,2,3,5,12] 0 [4,6,11] 1
def a811 : Tr := Tr.leaf [0,7,1,2,3,5,12] 2 [4,6,11] 1
def a812 : Tr := Tr.leaf [0,7,1,2,3,5,12] 3 [4,6,11] 1
def a813 : Tr := Tr.leaf [0,7,1,2,3,5,12] 4 [4,6,11] 1
def a814 : Tr := Tr.leaf [0,7,1,2,3,5,12] 5 [4,6,11] 1
def a815 : Tr := Tr.leaf [0,7,1,2,3,5,12,8] 3 [4,6,11] 1
def a816 : Tr := Tr.leaf [0,7,1,2,3,5,12,9] 4 [4,6,11] 1
def a817 : Tr := Tr.leaf [0,7,1,2,3,5,12,10] 3 [4,6,11] 1
def a818 : Tr := Tr.leaf [0,7,1,2] 0 [4,6,11,5] 1
def a819 : Tr := Tr.leaf [0,7,1,2] 2 [4,6,11,5] 1
def a820 : Tr := Tr.leaf [0,7,1,2] 1 [4,6,11,5] 1
def a821 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,6,11,5] 1
def a822 : Tr := Tr.leaf [0,7,1,2,9,10] 3 [4,6,11,5] 1
def a823 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,6,11,5] 1
def a824 : Tr := Tr.leaf [0,7,1,2,3,5] 0 [4,6,11] 1
def a825 : Tr := Tr.leaf [0,7,1,2,3,5] 2 [4,6,11] 1
def a826 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6,11] 1
def a827 : Tr := Tr.leaf [0,7,1,2,3,5] 4 [4,6,11] 1
def a828 : Tr := Tr.leaf [0,7,1,2,3,5] 1 [4,6,11] 1
def a829 : Tr := Tr.leaf [0,7,1,2,3,5,8] 3 [4,6,11] 1
def a830 : Tr := Tr.leaf [0,7,1,2,3,5,9] 4 [4,6,11] 1
def a831 : Tr := Tr.leaf [0,7,1,2,3,5,10] 3 [4,6,11] 1
def a832 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,1,8,9,3,5,11] 5
def a833 : Tr := Tr.leaf [0,7,1,2,3,5,13] 2 [4,6,11] 1
def a834 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,6,11,5] 1
def a835 : Tr := Tr.leaf [0,7,1,2,3,5,12,13] 2 [4,6,11] 1
def a836 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,12] 0
def a837 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,13] 0
def a838 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9] 1
def a839 : Tr := Tr.leaf [0,7,2,5,12] 0 [4,1,8,9,3,6] 1
def a840 : Tr := Tr.leaf [0,13,1,2,3,5,12] 2 [4,6,7] 0
def a841 : Tr := Tr.leaf [0,7,2,5,12] 2 [4,1,8,9,3,6] 1
def a842 : Tr := Tr.leaf [0,13,1,2,3,5,12] 4 [4,6,7] 0
def a843 : Tr := Tr.leaf [0,7,2,5,12] 3 [4,1,8,9,3,6] 1
def a844 : Tr := Tr.leaf [0,13,1,2,3,5,12,8] 3 [4,6,7] 0
def a845 : Tr := Tr.leaf [0,13,1,2,3,5,12,9] 3 [4,6,7] 0
def a846 : Tr := Tr.leaf [0,7,2,5,12,10] 2 [4,1,8,9,3,6] 1
def a847 : Tr := Tr.leaf [0,7,2,5,12,11] 3 [4,1,8,9,3,6] 1
def a848 : Tr := Tr.leaf [0,7,2,5,12,13] 1 [4,1,8,9,3,6] 1
def a849 : Tr := Tr.leaf [0,7,2] 0 [4,1,8,9,3,5,6] 1
def a850 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2] 1
def a851 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,8] 2
def a852 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,9] 2
def a853 : Tr := Tr.leaf [0,7,2,10] 2 [4,1,8,9,3,5,6] 1
def a854 : Tr := Tr.leaf [0,7,2,13] 1 [4,1,8,9,3,5,6] 1
def a855 : Tr := Tr.leaf [0,7,2,5] 0 [4,1,8,9,3,6] 1
def a856 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5] 1
def a857 : Tr := Tr.leaf [0,7,2,5] 2 [4,1,8,9,3,6] 1
def a858 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5] 3
def a859 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5,8] 2
def a860 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5,9] 2
def a861 : Tr := Tr.leaf [0,7,2,5,10] 2 [4,1,8,9,3,6] 1
def a862 : Tr := Tr.leaf [0,7,2,5,11] 3 [4,1,8,9,3,6] 1
def a863 : Tr := Tr.leaf [0,7,2,5,13] 1 [4,1,8,9,3,6] 1
def a864 : Tr := Tr.leaf [0,13,1,2,3,5,12,9] 4 [4,6,7] 0
def a865 : Tr := Tr.leaf [0,7,5,6] 0 [4,1,2,9,10] 2
def a866 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5,9] 3
def a867 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9] 2
def a868 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,13] 1
def a869 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,6,3,5] 1
def a870 : Tr := Tr.leaf [0,7,1] 0 [4,6,8,2,3,5] 1
def a871 : Tr := Tr.leaf [0,7,1,3,11] 1 [4,6,8,2,5] 1
def a872 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,8,9,3] 1
def a873 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,8,9,3] 1
def a874 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,8,9,3] 1
def a875 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,8,9,3] 1
def a876 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,8,9,3] 1
def a877 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,8,9,3] 1
def a878 : Tr := Tr.leaf [0,7,1,2,5,12,11] 4 [4,6,8,9,3] 1
def a879 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,8,9,3] 1
def a880 : Tr := Tr.leaf [0,7,1,2] 0 [4,6,8,9,3,5] 1
def a881 : Tr := Tr.leaf [0,7,1,2] 2 [4,6,8,9,3,5] 1
def a882 : Tr := Tr.leaf [0,7,1,2] 1 [4,6,8,9,3,5] 1
def a883 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,6,8,9,3,5] 1
def a884 : Tr := Tr.leaf [0,7,1,2,11] 1 [4,6,8,9,3,5] 1
def a885 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,6,8,9,3,5] 1
def a886 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,8,9,3] 1
def a887 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,8,9,3] 1
def a888 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,8,9,3] 1
def a889 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,8,9,3] 1
def a890 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,8,9,3] 1
def a891 : Tr := Tr.leaf [0,7,1,2,5,11] 4 [4,6,8,9,3] 1
def a892 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,8,9,3] 1
def a893 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9] 0
def a894 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9,5] 1
def a895 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9] 1
def a896 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9] 2
def a897 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9,12] 0
def a898 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9,13] 0
def a899 : Tr := Tr.leaf [0,7,1] 1 [4,6,8,2,3,5] 1
def a900 : Tr := Tr.leaf [0,7,1,9,3,11] 1 [4,6,8,2,5] 1
def a901 : Tr := Tr.leaf [0,7,1,10,3,11] 1 [4,6,8,2,5] 1
def a902 : Tr := Tr.leaf [0,7,1,11] 1 [4,6,8,2,3,5] 1
def a903 : Tr := Tr.leaf [0,7,1,13] 2 [4,6,8,2,3,5] 1
def a904 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,9,3,5] 1
def a905 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,9,3,5] 1
def a906 : Tr := Tr.leaf [0,7,1,8,3,11] 1 [4,6,9,10,2,5] 1
def a907 : Tr := Tr.leaf [0,7,1] 0 [4,6,9,3,5] 1
def a908 : Tr := Tr.leaf [0,7,1,3,11] 1 [4,6,9,10,2,5] 1
def a909 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,9,3] 1
def a910 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,9,3] 1
def a911 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,9,3] 1
def a912 : Tr := Tr.leaf [0,7,1,2] 0 [4,6,9,3,5] 1
def a913 : Tr := Tr.leaf [0,7,1,2] 2 [4,6,9,3,5] 1
def a914 : Tr := Tr.leaf [0,7,1,2] 1 [4,6,9,3,5] 1
def a915 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,6,9,3,5] 1
def a916 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,6,9,3,5] 1
def a917 : Tr := Tr.leaf [0,7,1,2,11] 1 [4,6,9,3,5] 1
def a918 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,6,9,3,5] 1
def a919 : Tr := Tr.leaf [0,7,6] 0 [4,1,2,3,5,12] 3
def a920 : Tr := Tr.leaf [0,7,8,6] 0 [4,1,2,3,5,12] 3
def a921 : Tr := Tr.leaf [0,7,11,6] 0 [4,1,2,3,5,12] 3
def a922 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3,5,6,9] 2
def a923 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,9,3] 1
def a924 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,9,3] 1
def a925 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,6,9,3] 1
def a926 : Tr := Tr.leaf [0,13,1,8,9,3,5,12] 4 [4,6,7,2] 0
def a927 : Tr := Tr.leaf [0,7,3,5,6] 0 [4,1,2,9] 2
def a928 : Tr := Tr.leaf [0,7,8,6] 0 [4,1,2,3,5,12] 0
def a929 : Tr := Tr.leaf [0,7,10,3,5,6] 0 [4,1,2,9] 2
def a930 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,1,2,9] 2
def a931 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,9] 2
def a932 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,9,3] 1
def a933 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,9,3] 1
def a934 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,9,3] 1
def a935 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,9,3] 1
def a936 : Tr := Tr.leaf [0,7,1,2,5,8] 3 [4,6,9,3] 1
def a937 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,1,8,9,3,5] 3
def a938 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,9,3] 1
def a939 : Tr := Tr.leaf [0,7,1,2,5,11] 4 [4,6,9,3] 1
def a940 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,9,3] 1
def a941 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,9,3] 1
def a942 : Tr := Tr.leaf [0,7,1,2,5,12,11] 4 [4,6,9,3] 1
def a943 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,9,3] 1
def a944 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9] 0
def a945 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,5] 1
def a946 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9] 1
def a947 : Tr := Tr.leaf [0,7,13] 1 [4,1,2,3,5,6,9] 3
def a948 : Tr := Tr.leaf [0,7,3,5,6] 0 [4,1,2,9,10] 2
def a949 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,1,2,9,10] 2
def a950 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,9,10] 2
def a951 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,8] 1
def a952 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,12] 0
def a953 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,13] 0
def a954 : Tr := Tr.leaf [0,7,1] 1 [4,6,9,3,5] 1
def a955 : Tr := Tr.leaf [0,7,1,10] 1 [4,6,9,3,5] 1
def a956 : Tr := Tr.leaf [0,7,1,11] 1 [4,6,9,3,5] 1
def a957 : Tr := Tr.leaf [0,7,1,13] 2 [4,6,9,3,5] 1
def a958 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,9,3,5] 1
def a959 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,6,9,3,5] 1
def a960 : Tr := Tr.leaf [0,7,1,8,11] 1 [4,6,9,3,5] 1
def a961 : Tr := Tr.leaf [0,7,1,8,13] 2 [4,6,9,3,5] 1
def a962 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,6,11,5] 1
def a963 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10] 2
def a964 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10] 3
def a965 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,1,8,9,10,13] 1
def a966 : Tr := Tr.leaf [0,5,6] 0 [4,1,2,3,11,7] 1
def a967 : Tr := Tr.leaf [0,6] 0 [4,1,2,3,5,12] 0
def a968 : Tr := Tr.leaf [0,8,9,3,6] 0 [4,1,2,5,12] 0
def a969 : Tr := Tr.leaf [0,9,3,6] 0 [4,1,2,5,12] 0
def a970 : Tr := Tr.leaf [0,10,2,5,6] 0 [4,1,8,9,3,11,7] 1
def a971 : Tr := Tr.leaf [0,11,6] 0 [4,1,2,3,5,12] 0
def a972 : Tr := Tr.leaf [0,12,6] 0 [4,1,2,3,11,7] 1
def a973 : Tr := Tr.leaf [0,13,5,6] 0 [4,1,2,3,11,7] 1
def a974 : Tr := Tr.leaf [0,13,6] 0 [4,1,2,3,5,12] 0
def a975 : Tr := Tr.leaf [0,13,8,9,3,6] 0 [4,1,2,5,12] 0
def a976 : Tr := Tr.leaf [0,13,9,3,6] 0 [4,1,2,5,12] 0
def a977 : Tr := Tr.leaf [0,13,10,2,5,6] 0 [4,1,8,9,3,11,7] 1
def a978 : Tr := Tr.leaf [0,13,11,6] 0 [4,1,2,3,5,12] 0
def a979 : Tr := Tr.leaf [0,13,12,6] 0 [4,1,2,3,11,7] 1
def a980 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7] 0
def a981 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,1,8,9,10] 0
def a982 : Tr := Tr.leaf [0,7,1,8,9,3,11] 1 [4,6,2] 0
def a983 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,3,6] 1
def a984 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,3,6] 1
def a985 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,3,6] 1
def a986 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,3,6] 1
def a987 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,3,6] 1
def a988 : Tr := Tr.leaf [0,7,1,2,5,12,9,10] 3 [4,3,6] 1
def a989 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,3,6] 1
def a990 : Tr := Tr.leaf [0,7,1,2,5,12,11] 4 [4,3,6] 1
def a991 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,3,6] 1
def a992 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,8,9,10] 0
def a993 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,9,10] 0
def a994 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,10] 0
def a995 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,13,1,8,9,10] 0
def a996 : Tr := Tr.leaf [0,7,1,2,11,6] 0 [4,3,5,12] 0
def a997 : Tr := Tr.leaf [0,13,1,8,9,3,5] 0 [4,6,7,2,12] 0
def a998 : Tr := Tr.leaf [0,7,2,3,5] 2 [4,6,1,8,9,10] 0
def a999 : Tr := Tr.leaf [0,7,1,8,9,3,11] 1 [4,6,2,5] 2
def a1000 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,3,6] 1
def a1001 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6] 0
def a1002 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6,8,9,10] 0
def a1003 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6,9,10] 0
def a1004 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6,10] 0
def a1005 : Tr := Tr.leaf [0,7,1,2,3,5] 3 [4,6,12] 0
def a1006 : Tr := Tr.leaf [0,7,2,3,5] 2 [4,6,13,1,8,9,10] 0
def a1007 : Tr := Tr.leaf [0,13,1,2,12,6] 0 [4,3,5,7] 2
def a1008 : Tr := Tr.leaf [0,13,1,8,9,10,5,6] 0 [4,3,11,7,2] 1
def a1009 : Tr := Tr.leaf [0,13,1,8,9,10,12,6] 0 [4,3,11,7,2] 1
def a1010 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,11,7,12] 0
def a1011 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,11,7] 0
def a1012 : Tr := Tr.leaf [0,7,1,2] 0 [4,8,9,3,5,12] 0
def a1013 : Tr := Tr.leaf [0,7,1,2] 2 [4,8,9,3,5,12] 0
def a1014 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2] 0
def a1015 : Tr := Tr.leaf [0,7,1,2,6] 0 [4,8,9,3,5,12] 0
def a1016 : Tr := Tr.leaf [0,7,1,2] 1 [4,8,9,3,5,12] 0
def a1017 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2] 1
def a1018 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2,9,10] 2
def a1019 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,8,9,3,5,12] 0
def a1020 : Tr := Tr.leaf [0,7,1,2,11,6] 0 [4,8,9,3,5,12] 0
def a1021 : Tr := Tr.leaf [0,7,5,6] 0 [4,8,2,12] 0
def a1022 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,8,9,3,5,12] 0
def a1023 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,11,7,12] 0
def a1024 : Tr := Tr.leaf [0,13,1,5,6] 0 [4,8,2,3,11,7] 2
def a1025 : Tr := Tr.leaf [0,13,1,12,6] 0 [4,8,2,3,11,7] 2
def a1026 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,11,7] 0
def a1027 : Tr := Tr.leaf [0,7,1,2] 0 [4,9,3,5,12] 0
def a1028 : Tr := Tr.leaf [0,7,1,2] 2 [4,9,3,5,12] 0
def a1029 : Tr := Tr.leaf [0,7,5,6] 0 [4,9,10,2] 0
def a1030 : Tr := Tr.leaf [0,7,1,2,6] 0 [4,9,3,5,12] 0
def a1031 : Tr := Tr.leaf [0,7,1,2] 1 [4,9,3,5,12] 0
def a1032 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,9,3,5,12] 0
def a1033 : Tr := Tr.leaf [0,7,5,6] 0 [4,9,10,2] 1
def a1034 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,9,3,5,12] 0
def a1035 : Tr := Tr.leaf [0,7,1,2,11,6] 0 [4,9,3,5,12] 0
def a1036 : Tr := Tr.leaf [0,7,5,6] 0 [4,9,10,2,12] 0
def a1037 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,9,3,5,12] 0
def a1038 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,11,7,12] 0
def a1039 : Tr := Tr.leaf [0,1,8,9,3,6] 0 [4,13,7,2,5,12] 0
def a1040 : Tr := Tr.leaf [0,3,6] 0 [4,13,1,2,5,12] 0
def a1041 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,1,8,9,10] 1
def a1042 : Tr := Tr.leaf [0,7,2,6] 0 [4,13,1,8,9,3,5,12] 5
def a1043 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,13,1,8,9,3,5] 5
def a1044 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,13,1,8,9,3,5] 0
def a1045 : Tr := Tr.leaf [0,7,2,6] 0 [4,13,1,8,9,3,5,12] 0
def a1046 : Tr := Tr.leaf [0,7,2,11,6] 0 [4,13,1,8,9,3,5,12] 0
def a1047 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,13,1,8,9,3,5,11] 6
def a1048 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,13,1,8,9,10] 1
def a1049 : Tr := Tr.leaf [0,7,1,8,9,10] 1 [4,13,3,5,12] 0
def a1050 : Tr := Tr.leaf [0,7] 0 [4,6,1,2,3,5] 1
def a1051 : Tr := Tr.leaf [0,7,2,5,12] 0 [4,6,1,8,9,3] 1
def a1052 : Tr := Tr.leaf [0,7,2,5,12] 2 [4,6,1,8,9,3] 1
def a1053 : Tr := Tr.leaf [0,7,2,5,12] 3 [4,6,1,8,9,3] 1
def a1054 : Tr := Tr.leaf [0,7,2,5,12] 1 [4,6,1,8,9,3] 1
def a1055 : Tr := Tr.leaf [0,7,2,5,12,10] 2 [4,6,1,8,9,3] 1
def a1056 : Tr := Tr.leaf [0,7,2,5,12,11] 3 [4,6,1,8,9,3] 1
def a1057 : Tr := Tr.leaf [0,7,2,5,12,13] 1 [4,6,1,8,9,3] 1
def a1058 : Tr := Tr.leaf [0,7,2] 0 [4,6,1,8,9,3,5] 1
def a1059 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2] 2
def a1060 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2] 0
def a1061 : Tr := Tr.leaf [0,7,2] 1 [4,6,1,8,9,3,5] 1
def a1062 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,8] 3
def a1063 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,9] 3
def a1064 : Tr := Tr.leaf [0,7,2,10] 2 [4,6,1,8,9,3,5] 1
def a1065 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,12] 0
def a1066 : Tr := Tr.leaf [0,7,2,13] 1 [4,6,1,8,9,3,5] 1
def a1067 : Tr := Tr.leaf [0,7,2,5] 0 [4,6,1,8,9,3] 1
def a1068 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5] 2
def a1069 : Tr := Tr.leaf [0,7,2,5] 2 [4,6,1,8,9,3] 1
def a1070 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5] 4
def a1071 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5] 0
def a1072 : Tr := Tr.leaf [0,7,2,5] 1 [4,6,1,8,9,3] 1
def a1073 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5,8] 3
def a1074 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5,9] 3
def a1075 : Tr := Tr.leaf [0,7,2,5,10] 2 [4,6,1,8,9,3] 1
def a1076 : Tr := Tr.leaf [0,7,2,5,11] 3 [4,6,1,8,9,3] 1
def a1077 : Tr := Tr.leaf [0,7,2,5,13] 1 [4,6,1,8,9,3] 1
def a1078 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,5,12] 0
def a1079 : Tr := Tr.leaf [0,7] 0 [4,6,8,2,3,5] 1
def a1080 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,12] 0
def a1081 : Tr := Tr.leaf [0,7,1,8] 0 [4,6,9,2,3,5] 1
def a1082 : Tr := Tr.leaf [0,7,1,8] 2 [4,6,9,2,3,5] 1
def a1083 : Tr := Tr.leaf [0,7,1,8,3,11] 1 [4,6,9,2,5] 1
def a1084 : Tr := Tr.leaf [0,7,2,3,6] 0 [4,13,1,8,5,12] 0
def a1085 : Tr := Tr.leaf [0,7,1] 0 [4,6,9,2,3,5] 1
def a1086 : Tr := Tr.leaf [0,7,1,3,11] 1 [4,6,9,2,5] 1
def a1087 : Tr := Tr.leaf [0,7] 0 [4,6,9,2,3,5] 1
def a1088 : Tr := Tr.leaf [0,7,6] 0 [4,13,1,2,3,5,12] 4
def a1089 : Tr := Tr.leaf [0,7,8,6] 0 [4,13,1,2,3,5,12] 4
def a1090 : Tr := Tr.leaf [0,7,11,6] 0 [4,13,1,2,3,5,12] 4
def a1091 : Tr := Tr.leaf [0,7,12,3,11] 1 [4,6,9,2,5] 1
def a1092 : Tr := Tr.leaf [0,7,13] 1 [4,6,9,2,3,5] 1
def a1093 : Tr := Tr.leaf [0,7,3,5,6] 0 [4,13,1,2,9] 3
def a1094 : Tr := Tr.leaf [0,7,8,6] 0 [4,13,1,2,3,5,12] 0
def a1095 : Tr := Tr.leaf [0,7,10,3,5,6] 0 [4,13,1,2,9] 3
def a1096 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,13,1,2,9] 3
def a1097 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,9] 3
def a1098 : Tr := Tr.leaf [0,7,2,12,6] 0 [4,13,1,8,9,3,5] 4
def a1099 : Tr := Tr.leaf [0,7,1] 1 [4,6,9,2,3,5] 1
def a1100 : Tr := Tr.leaf [0,7,1,10,3,11] 1 [4,6,9,2,5] 1
def a1101 : Tr := Tr.leaf [0,7,1,11] 1 [4,6,9,2,3,5] 1
def a1102 : Tr := Tr.leaf [0,7,1,13] 2 [4,6,9,2,3,5] 1
def a1103 : Tr := Tr.leaf [0,7,1,8] 1 [4,6,9,2,3,5] 1
def a1104 : Tr := Tr.leaf [0,7,1,8,10,3,11] 1 [4,6,9,2,5] 1
def a1105 : Tr := Tr.leaf [0,7,1,8,11] 1 [4,6,9,2,3,5] 1
def a1106 : Tr := Tr.leaf [0,7,2,3,5,6] 0 [4,13,1,8,12] 0
def a1107 : Tr := Tr.leaf [0,7,1,8,13] 2 [4,6,9,2,3,5] 1
def a1108 : Tr := Tr.leaf [0,7,1,2,3,11] 1 [4,6,13] 1
def a1109 : Tr := Tr.leaf [0,7,1] 0 [4,13,8,2,3,5,12] 0
def a1110 : Tr := Tr.leaf [0,7,1] 1 [4,13,8,2,3,5,12] 0
def a1111 : Tr := Tr.leaf [0,7,1,8] 0 [4,13,9,2,3,5,12] 0
def a1112 : Tr := Tr.leaf [0,7,1,8] 2 [4,13,9,2,3,5,12] 0
def a1113 : Tr := Tr.leaf [0,7,1,8] 1 [4,13,9,2,3,5,12] 0
def a1114 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,1,8,9] 1
def a1115 : Tr := Tr.leaf [0,7,2,3,11] 1 [4,6,13,1,8,9] 1
def a1116 : Tr := Tr.leaf [0,7,1,8,9] 1 [4,13,3,5,12] 0
def a1117 : Tr := Tr.leaf [0,7,5,6] 0 [4,13,1,2,9,10] 3
def a1118 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5,9] 4
def a1119 : Tr := Tr.leaf [0,7,1,8,9] 1 [4,6,3,5] 1
def a1120 : Tr := Tr.leaf [0,7] 0 [4,6,9,3,5] 1
def a1121 : Tr := Tr.leaf [0,7,12,3,11] 1 [4,6,9,10,2,5] 1
def a1122 : Tr := Tr.leaf [0,7,3,5,6] 0 [4,13,1,2,9,10] 3
def a1123 : Tr := Tr.leaf [0,7,11,5,6] 0 [4,13,1,2,9,10] 3
def a1124 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,9,10] 3
def a1125 : Tr := Tr.leaf [0,7,1,8,9] 1 [4,6,11,5] 1
def a1126 : Tr := Tr.leaf [0,7,1,8] 0 [4,13,9,3,5,12] 0
def a1127 : Tr := Tr.leaf [0,7,1,8] 2 [4,13,9,3,5,12] 0
def a1128 : Tr := Tr.leaf [0,7,1,8] 1 [4,13,9,3,5,12] 0
def a1129 : Tr := Tr.leaf [0,7,1,8,10] 1 [4,13,9,3,5,12] 0
def a1130 : Tr := Tr.leaf [0,5,6] 0 [4,13,1,2,3,11,7] 2
def a1131 : Tr := Tr.leaf [0,8,9,3,6] 0 [4,13,1,2,5,12] 0
def a1132 : Tr := Tr.leaf [0,9,3,6] 0 [4,13,1,2,5,12] 0
def a1133 : Tr := Tr.leaf [0,11,6] 0 [4,13,1,2,3,5,12] 0
def a1134 : Tr := Tr.leaf [0,12,6] 0 [4,13,1,2,3,11,7] 2
def a1135 : Tr := Tr.leaf [0,13,2,5,6] 0 [4,1,8,9,3,7] 1
def a1136 : Tr := Tr.leaf [0,13,3,11,6] 0 [4,1,2,5,12] 0
def a1137 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,10,5,12] 0
def a1138 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,10,6] 1
def a1139 : Tr := Tr.leaf [0,1,8,9,3,7] 1 [4,6,2,5] 1
def a1140 : Tr := Tr.leaf [0,1,2,5,12] 0 [4,6,3,11] 1
def a1141 : Tr := Tr.leaf [0,1,2,5,12] 1 [4,6,3,11] 1
def a1142 : Tr := Tr.leaf [0,1,2,5,12] 2 [4,6,3,11] 1
def a1143 : Tr := Tr.leaf [0,1,2,5,12] 3 [4,6,3,11] 1
def a1144 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,3,11] 1
def a1145 : Tr := Tr.leaf [0,1,2,5,12,8] 2 [4,6,3,11] 1
def a1146 : Tr := Tr.leaf [0,1,2,5,12,9,10] 2 [4,6,3,11] 1
def a1147 : Tr := Tr.leaf [0,1,2,5,12,10] 2 [4,6,3,11] 1
def a1148 : Tr := Tr.leaf [0,1,2,5,12,13] 1 [4,6,3,11] 1
def a1149 : Tr := Tr.leaf [0,1,2,5] 0 [4,6,3,11] 1
def a1150 : Tr := Tr.leaf [0,1,2,5] 1 [4,6,3,11] 1
def a1151 : Tr := Tr.leaf [0,1,2,5] 2 [4,6,3,11] 1
def a1152 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,3,11] 1
def a1153 : Tr := Tr.leaf [0,1,2,5,8] 2 [4,6,3,11] 1
def a1154 : Tr := Tr.leaf [0,1,2,5,9,10] 2 [4,6,3,11] 1
def a1155 : Tr := Tr.leaf [0,1,2,5,10] 2 [4,6,3,11] 1
def a1156 : Tr := Tr.leaf [0,1,2,5,13] 1 [4,6,3,11] 1
def a1157 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6] 0
def a1158 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,5] 1
def a1159 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9,10] 1
def a1160 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,10] 1
def a1161 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,10] 1
def a1162 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,11,5] 1
def a1163 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,12] 0
def a1164 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,13] 0
def a1165 : Tr := Tr.leaf [0,7,3] 1 [4,1,2,5,6] 1
def a1166 : Tr := Tr.leaf [0,7,2,5,12] 1 [4,1,8,9,3,11,6] 1
def a1167 : Tr := Tr.leaf [0,7,8,9,3] 1 [4,1,2,5,6] 1
def a1168 : Tr := Tr.leaf [0,7,9,3] 1 [4,1,2,5,6] 1
def a1169 : Tr := Tr.leaf [0,7,10,3] 1 [4,1,2,5,6] 1
def a1170 : Tr := Tr.leaf [0,7,2,5] 1 [4,1,8,9,3,11,6] 1
def a1171 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,5,6] 1
def a1172 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,6] 1
def a1173 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,11,5,6] 1
def a1174 : Tr := Tr.leaf [0,1,3,7] 1 [4,6,8,2,5] 1
def a1175 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,5,12] 0
def a1176 : Tr := Tr.leaf [0,7,3] 1 [4,1,2,5,6,8] 2
def a1177 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,8,9,3,11] 1
def a1178 : Tr := Tr.leaf [0,7,9,3] 1 [4,1,2,5,6,8] 2
def a1179 : Tr := Tr.leaf [0,7,10,3] 1 [4,1,2,5,6,8] 2
def a1180 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,8,9,3,11] 1
def a1181 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9] 0
def a1182 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9,5] 1
def a1183 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9] 1
def a1184 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9] 2
def a1185 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9,11,5] 1
def a1186 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9,12] 0
def a1187 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,8,9,13] 0
def a1188 : Tr := Tr.leaf [0,1,9,3,7] 1 [4,6,8,2,5] 1
def a1189 : Tr := Tr.leaf [0,1,10,3,7] 1 [4,6,8,2,5] 1
def a1190 : Tr := Tr.leaf [0,1,8,3,7] 1 [4,6,9,10,2,5] 1
def a1191 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,5,12] 0
def a1192 : Tr := Tr.leaf [0,1,3,7] 1 [4,6,9,10,2,5] 1
def a1193 : Tr := Tr.leaf [0,1,2,5,12] 0 [4,6,9,3,11] 1
def a1194 : Tr := Tr.leaf [0,1,2,5,12] 1 [4,6,9,3,11] 1
def a1195 : Tr := Tr.leaf [0,1,2,5,12] 2 [4,6,9,3,11] 1
def a1196 : Tr := Tr.leaf [0,1,2,5,12] 3 [4,6,9,3,11] 1
def a1197 : Tr := Tr.leaf [0,1,2,5,12,7] 1 [4,6,9,3,11] 1
def a1198 : Tr := Tr.leaf [0,1,2,5,12,8] 2 [4,6,9,3,11] 1
def a1199 : Tr := Tr.leaf [0,1,2,5,12,10] 2 [4,6,9,3,11] 1
def a1200 : Tr := Tr.leaf [0,1,2,5,12,13] 1 [4,6,9,3,11] 1
def a1201 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,3,5] 1
def a1202 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7] 0
def a1203 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7] 1
def a1204 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,8] 1
def a1205 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,10,3,5] 1
def a1206 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,11,5] 1
def a1207 : Tr := Tr.leaf [0,1,2,9] 2 [4,6,7,13] 0
def a1208 : Tr := Tr.leaf [0,1,2,5] 0 [4,6,9,3,11] 1
def a1209 : Tr := Tr.leaf [0,1,2,5] 1 [4,6,9,3,11] 1
def a1210 : Tr := Tr.leaf [0,1,2,5] 2 [4,6,9,3,11] 1
def a1211 : Tr := Tr.leaf [0,1,2,5,7] 1 [4,6,9,3,11] 1
def a1212 : Tr := Tr.leaf [0,1,2,5,8] 2 [4,6,9,3,11] 1
def a1213 : Tr := Tr.leaf [0,1,2,5,10] 2 [4,6,9,3,11] 1
def a1214 : Tr := Tr.leaf [0,1,2,5,13] 1 [4,6,9,3,11] 1
def a1215 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9] 0
def a1216 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,5] 1
def a1217 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9] 1
def a1218 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,3,5] 1
def a1219 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7] 0
def a1220 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7] 1
def a1221 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,8] 1
def a1222 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,11,5] 1
def a1223 : Tr := Tr.leaf [0,1,2,9,10] 2 [4,6,7,13] 0
def a1224 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,8] 1
def a1225 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,11,5] 1
def a1226 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,12] 0
def a1227 : Tr := Tr.leaf [0,1,2,3,7] 1 [4,6,9,13] 0
def a1228 : Tr := Tr.leaf [0,1,8,9,3,7] 1 [4,6,10,2,5] 1
def a1229 : Tr := Tr.leaf [0,7,2,3] 1 [4,1,8,9,10,11,5,12] 0
def a1230 : Tr := Tr.leaf [0,2,5,6] 0 [4,1,8,9,3,7] 1
def a1231 : Tr := Tr.leaf [0,3,11,6] 0 [4,1,2,5,12] 0
def a1232 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,3,11] 1
def a1233 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,3,11] 1
def a1234 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,3,11] 1
def a1235 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,3,11] 1
def a1236 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,3,11] 1
def a1237 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,6,3,11] 1
def a1238 : Tr := Tr.leaf [0,7,1,2,5,12,9,10] 3 [4,6,3,11] 1
def a1239 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,3,11] 1
def a1240 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,3,11] 1
def a1241 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,3,11] 1
def a1242 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,3,11] 1
def a1243 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,3,11] 1
def a1244 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,3,11] 1
def a1245 : Tr := Tr.leaf [0,7,1,2,5,8] 3 [4,6,3,11] 1
def a1246 : Tr := Tr.leaf [0,7,1,2,5,9,10] 3 [4,6,3,11] 1
def a1247 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,3,11] 1
def a1248 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,3,11] 1
def a1249 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,10] 1
def a1250 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,10] 1
def a1251 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,10] 1
def a1252 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,13] 0
def a1253 : Tr := Tr.leaf [0,7,2,5,12] 0 [4,1,8,9,3,11,6] 1
def a1254 : Tr := Tr.leaf [0,7,2,5,12] 2 [4,1,8,9,3,11,6] 1
def a1255 : Tr := Tr.leaf [0,7,2,5,12] 3 [4,1,8,9,3,11,6] 1
def a1256 : Tr := Tr.leaf [0,7,2,5,12,10] 2 [4,1,8,9,3,11,6] 1
def a1257 : Tr := Tr.leaf [0,13,1,2,3,5,12,11] 5 [4,6,7] 0
def a1258 : Tr := Tr.leaf [0,7,2,5,12,13] 1 [4,1,8,9,3,11,6] 1
def a1259 : Tr := Tr.leaf [0,7,2,5] 0 [4,1,8,9,3,11,6] 1
def a1260 : Tr := Tr.leaf [0,7,2,5] 2 [4,1,8,9,3,11,6] 1
def a1261 : Tr := Tr.leaf [0,7,2,5,10] 2 [4,1,8,9,3,11,6] 1
def a1262 : Tr := Tr.leaf [0,7,12,6] 0 [4,1,2,3,5,11] 4
def a1263 : Tr := Tr.leaf [0,7,2,5,13] 1 [4,1,8,9,3,11,6] 1
def a1264 : Tr := Tr.leaf [0,7,1,3] 1 [4,6,8,2,5] 1
def a1265 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,8,9,3,11] 1
def a1266 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,8,9,3,11] 1
def a1267 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,8,9,3,11] 1
def a1268 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,8,9,3,11] 1
def a1269 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,8,9,3,11] 1
def a1270 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,8,9,3,11] 1
def a1271 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,8,9,3,11] 1
def a1272 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,8,9,3,11] 1
def a1273 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,8,9,3,11] 1
def a1274 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,8,9,3,11] 1
def a1275 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,8,9,3,11] 1
def a1276 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,8,9,3,11] 1
def a1277 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,8,9,3,11] 1
def a1278 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9] 0
def a1279 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,5] 1
def a1280 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9] 1
def a1281 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9] 2
def a1282 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,11,5] 1
def a1283 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,12] 0
def a1284 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,13] 0
def a1285 : Tr := Tr.leaf [0,7,1,9,3] 1 [4,6,8,2,5] 1
def a1286 : Tr := Tr.leaf [0,7,1,10,3] 1 [4,6,8,2,5] 1
def a1287 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,6,9,10,2,5] 1
def a1288 : Tr := Tr.leaf [0,7,1,3] 1 [4,6,9,10,2,5] 1
def a1289 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,6,9,3,11] 1
def a1290 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,6,9,3,11] 1
def a1291 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,6,9,3,11] 1
def a1292 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,6,9,3,11] 1
def a1293 : Tr := Tr.leaf [0,7,1,2,5,12] 1 [4,6,9,3,11] 1
def a1294 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,6,9,3,11] 1
def a1295 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,6,9,3,11] 1
def a1296 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,6,9,3,11] 1
def a1297 : Tr := Tr.leaf [0,13,1,2,9] 3 [4,6,7] 0
def a1298 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,6,9,3,11] 1
def a1299 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,6,9,3,11] 1
def a1300 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,6,9,3,11] 1
def a1301 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,6,9,3,11] 1
def a1302 : Tr := Tr.leaf [0,7,1,2,5,8] 3 [4,6,9,3,11] 1
def a1303 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,6,9,3,11] 1
def a1304 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,6,9,3,11] 1
def a1305 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9] 0
def a1306 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,5] 1
def a1307 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9] 1
def a1308 : Tr := Tr.leaf [0,13,1,2,9,10] 3 [4,6,7] 0
def a1309 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,8] 1
def a1310 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,11,5] 1
def a1311 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,12] 0
def a1312 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,13] 0
def a1313 : Tr := Tr.leaf [0,5,6] 0 [4,1,2,3,7] 1
def a1314 : Tr := Tr.leaf [0,8,9,3,11,6] 0 [4,1,2,5,12] 0
def a1315 : Tr := Tr.leaf [0,9,3,11,6] 0 [4,1,2,5,12] 0
def a1316 : Tr := Tr.leaf [0,10,2,5,6] 0 [4,1,8,9,3,7] 1
def a1317 : Tr := Tr.leaf [0,11,5,6] 0 [4,1,2,3,7] 1
def a1318 : Tr := Tr.leaf [0,12,6] 0 [4,1,2,3,7] 1
def a1319 : Tr := Tr.leaf [0,13,5,6] 0 [4,1,2,3,7] 1
def a1320 : Tr := Tr.leaf [0,13,8,9,3,11,6] 0 [4,1,2,5,12] 0
def a1321 : Tr := Tr.leaf [0,13,9,3,11,6] 0 [4,1,2,5,12] 0
def a1322 : Tr := Tr.leaf [0,13,10,2,5,6] 0 [4,1,8,9,3,7] 1
def a1323 : Tr := Tr.leaf [0,13,11,5,6] 0 [4,1,2,3,7] 1
def a1324 : Tr := Tr.leaf [0,13,12,6] 0 [4,1,2,3,7] 1
def a1325 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7] 0
def a1326 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,1,8,9,10] 0
def a1327 : Tr := Tr.leaf [0,7,1,2] 0 [4,3,5,6] 1
def a1328 : Tr := Tr.leaf [0,7,1,2] 2 [4,3,5,6] 1
def a1329 : Tr := Tr.leaf [0,7,1,2,5,12] 0 [4,3,11,6] 1
def a1330 : Tr := Tr.leaf [0,7,1,2,5,12] 2 [4,3,11,6] 1
def a1331 : Tr := Tr.leaf [0,7,1,2,5,12] 3 [4,3,11,6] 1
def a1332 : Tr := Tr.leaf [0,7,1,2,5,12] 4 [4,3,11,6] 1
def a1333 : Tr := Tr.leaf [0,7,1,2,5,12,8] 3 [4,3,11,6] 1
def a1334 : Tr := Tr.leaf [0,7,1,2,5,12,9,10] 3 [4,3,11,6] 1
def a1335 : Tr := Tr.leaf [0,7,1,2,5,12,10] 3 [4,3,11,6] 1
def a1336 : Tr := Tr.leaf [0,7,1,2,5,12,13] 2 [4,3,11,6] 1
def a1337 : Tr := Tr.leaf [0,7,1,2] 1 [4,3,5,6] 1
def a1338 : Tr := Tr.leaf [0,7,1,2,8] 3 [4,3,5,6] 1
def a1339 : Tr := Tr.leaf [0,7,1,2,9,10] 3 [4,3,5,6] 1
def a1340 : Tr := Tr.leaf [0,7,1,2,10] 3 [4,3,5,6] 1
def a1341 : Tr := Tr.leaf [0,7,1,2,5] 0 [4,3,11,6] 1
def a1342 : Tr := Tr.leaf [0,7,1,2,5] 2 [4,3,11,6] 1
def a1343 : Tr := Tr.leaf [0,7,1,2,5] 3 [4,3,11,6] 1
def a1344 : Tr := Tr.leaf [0,7,1,2,5] 1 [4,3,11,6] 1
def a1345 : Tr := Tr.leaf [0,7,1,2,5,8] 3 [4,3,11,6] 1
def a1346 : Tr := Tr.leaf [0,7,1,2,5,9,10] 3 [4,3,11,6] 1
def a1347 : Tr := Tr.leaf [0,7,1,2,5,10] 3 [4,3,11,6] 1
def a1348 : Tr := Tr.leaf [0,7,1,2,5,13] 2 [4,3,11,6] 1
def a1349 : Tr := Tr.leaf [0,7,1,2,13] 2 [4,3,5,6] 1
def a1350 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,8,9,10] 0
def a1351 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,9,10] 0
def a1352 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,6,10] 0
def a1353 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,13,1,8,9,10] 0
def a1354 : Tr := Tr.leaf [0,13,1,8,9,10,5,6] 0 [4,3,7,2] 1
def a1355 : Tr := Tr.leaf [0,13,1,8,9,10,12,6] 0 [4,3,7,2] 1
def a1356 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,3,7,12] 0
def a1357 : Tr := Tr.leaf [0,7,1,3] 1 [4,8,2,5,12] 0
def a1358 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,7] 0
def a1359 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,8,9,3,7,12] 0
def a1360 : Tr := Tr.leaf [0,13,1,5,6] 0 [4,8,2,3,7] 2
def a1361 : Tr := Tr.leaf [0,7,1,9,3] 1 [4,8,2,5,12] 0
def a1362 : Tr := Tr.leaf [0,7,1,10,3] 1 [4,8,2,5,12] 0
def a1363 : Tr := Tr.leaf [0,13,1,12,6] 0 [4,8,2,3,7] 2
def a1364 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,7] 0
def a1365 : Tr := Tr.leaf [0,13,1,2,5,6] 0 [4,9,3,7,12] 0
def a1366 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,8,9,10,5,12] 0
def a1367 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,1,8,9,10] 1
def a1368 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,13,2,5,12] 0
def a1369 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,13,5,12] 0
def a1370 : Tr := Tr.leaf [0,7,3] 1 [4,6,1,2,5] 1
def a1371 : Tr := Tr.leaf [0,7,2,5,12] 0 [4,6,1,8,9,3,11] 1
def a1372 : Tr := Tr.leaf [0,7,2,5,12] 2 [4,6,1,8,9,3,11] 1
def a1373 : Tr := Tr.leaf [0,7,2,5,12] 3 [4,6,1,8,9,3,11] 1
def a1374 : Tr := Tr.leaf [0,7,2,5,12] 1 [4,6,1,8,9,3,11] 1
def a1375 : Tr := Tr.leaf [0,7,2,5,12,10] 2 [4,6,1,8,9,3,11] 1
def a1376 : Tr := Tr.leaf [0,7,2,5,12,13] 1 [4,6,1,8,9,3,11] 1
def a1377 : Tr := Tr.leaf [0,7,8,9,3] 1 [4,6,1,2,5] 1
def a1378 : Tr := Tr.leaf [0,7,9,3] 1 [4,6,1,2,5] 1
def a1379 : Tr := Tr.leaf [0,7,10,3] 1 [4,6,1,2,5] 1
def a1380 : Tr := Tr.leaf [0,7,2,5] 0 [4,6,1,8,9,3,11] 1
def a1381 : Tr := Tr.leaf [0,7,2,5] 2 [4,6,1,8,9,3,11] 1
def a1382 : Tr := Tr.leaf [0,7,2,5] 1 [4,6,1,8,9,3,11] 1
def a1383 : Tr := Tr.leaf [0,7,2,5,10] 2 [4,6,1,8,9,3,11] 1
def a1384 : Tr := Tr.leaf [0,7,12,6] 0 [4,13,1,2,3,5,11] 5
def a1385 : Tr := Tr.leaf [0,7,2,5,13] 1 [4,6,1,8,9,3,11] 1
def a1386 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,5,12] 0
def a1387 : Tr := Tr.leaf [0,7,3] 1 [4,6,8,2,5] 1
def a1388 : Tr := Tr.leaf [0,7,9,3] 1 [4,6,8,2,5] 1
def a1389 : Tr := Tr.leaf [0,7,10,3] 1 [4,6,8,2,5] 1
def a1390 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,6,9,2,5] 1
def a1391 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,8,5,12] 0
def a1392 : Tr := Tr.leaf [0,7,1,3] 1 [4,6,9,2,5] 1
def a1393 : Tr := Tr.leaf [0,7,1,10,3] 1 [4,6,9,2,5] 1
def a1394 : Tr := Tr.leaf [0,7,1,8,10,3] 1 [4,6,9,2,5] 1
def a1395 : Tr := Tr.leaf [0,7,1,3] 1 [4,13,8,2,5,12] 0
def a1396 : Tr := Tr.leaf [0,7,1,9,3] 1 [4,13,8,2,5,12] 0
def a1397 : Tr := Tr.leaf [0,7,1,10,3] 1 [4,13,8,2,5,12] 0
def a1398 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,13,9,2,5,12] 0
def a1399 : Tr := Tr.leaf [0,7,1,8,10,3] 1 [4,13,9,2,5,12] 0
def a1400 : Tr := Tr.leaf [0,7,1,8,9,3] 1 [4,13,10,2,5,12] 0
def a1401 : Tr := Tr.leaf [0,7,1,2,3] 1 [4,13,11,5,12] 0
def a1402 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,8,9,5,12] 0
def a1403 : Tr := Tr.leaf [0,7,2,3] 1 [4,6,1,8,9] 1
def a1404 : Tr := Tr.leaf [0,7,1,8,3] 1 [4,13,9,10,2,5,12] 0
def a1405 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,8,9,11,5,12] 0
def a1406 : Tr := Tr.leaf [0,7,2,3] 1 [4,13,1,8,9,10,11,5,12] 0
def a1407 : Tr := Tr.leaf [0,11,5,6] 0 [4,13,1,2,3,7] 2
def a1408 : Tr := Tr.leaf [0,13,1,8,9,3,11] 3 [4,6,7,2,5] 1
def a1409 : Tr := Tr.leaf [0,13,1,8,9,3,11] 4 [4,6,7,2,5] 1
def a1410 : Tr := Tr.leaf [0,13,1,8,9,3,11,10] 5 [4,6,7,2,5] 1
def a1411 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,1,8,9,3,11,12] 0
def a1412 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,3,11,12] 0
def a1413 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,8,9,3,11,12] 0
def a1414 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,9,3,11,12] 0
def a1415 : Tr := Tr.leaf [0,7,1,2,5,6] 0 [4,10,3,11,12] 0
def a1416 : Tr := Tr.leaf [0,7,1,2,3,5,6] 0 [4,11,12] 0
def a1417 : Tr := Tr.leaf [0,7,2,5,6] 0 [4,13,1,8,9,3,11,12] 0
def a1418 : Tr := Tr.leaf [0,13,1,8,9,3,11] 1 [4,6,7,2,5] 1

def T1 : Tr :=
(B 9 0 a168
(B 9 1 a169
(B 9 2 (B 13 0 a170
(B 13 2 a171
(B 13 3 a172
(B 13 4 a173
(B 13 5 a174
(B 13 6 a175
(B 13 8 (B 1 0 a176
(B 1 3 a177
(B 1 4 a178
(B 1 5 a179
(B 1 6 a180
(B 1 7 a181
(B 1 9 a182
(B 1 10 a183
(B 1 11 a184
(B 1 12 a185
(B 1 13 a186
(X 1))))))))))))
(B 13 9 (B 8 0 a187
(B 8 1 a188
(B 8 3 a189
(B 8 4 a190
(B 8 5 a191
(B 8 6 a192
(B 8 7 a193
(B 8 10 a194
(B 8 11 a195
(B 8 12 a196
(B 8 13 a197
(X 8))))))))))))
(B 13 10 a198
(B 13 11 a199
(B 13 12 a200
(X 13))))))))))))
(B 9 4 a201
(B 9 5 a202
(B 9 6 a203
(B 9 7 (B 13 0 a170
(B 13 2 a171
(B 13 3 a204
(B 13 4 a173
(B 13 5 a174
(B 13 6 a175
(B 13 8 (B 1 0 a176
(B 1 3 a177
(B 1 4 a178
(B 1 5 a179
(B 1 6 a180
(B 1 7 a181
(B 1 9 a182
(B 1 10 a183
(B 1 11 a184
(B 1 12 a185
(B 1 13 a186
(X 1))))))))))))
(B 13 9 (B 8 0 a205
(B 8 1 a206
(B 8 3 a207
(B 8 4 a190
(B 8 5 a208
(B 8 6 a209
(B 8 7 a210
(B 8 10 a211
(B 8 11 a212
(B 8 12 a213
(B 8 13 a197
(X 8))))))))))))
(B 13 10 a198
(B 13 11 a199
(B 13 12 a200
(X 13))))))))))))
(B 9 8 a214
(B 9 11 a215
(B 9 12 a216
(B 9 13 a217
(X 9))))))))))))

def T2 : Tr :=
(B 4 1 (B 7 0 a4
(B 7 3 a5
(B 7 4 a6
(B 7 5 a7
(B 7 6 a8
(B 7 8 a9
(B 7 9 a10
(B 7 10 a11
(B 7 11 a12
(B 7 12 a13
(B 7 13 a14
(X 7))))))))))))
(B 4 2 a15
(B 4 3 (B 10 0 a16
(B 10 1 a17
(B 10 4 (B 7 0 a18
(B 7 3 (B 2 0 a19
(B 2 1 a20
(B 2 4 (B 12 0 a21
(B 12 1 a22
(B 12 2 a23
(B 12 3 a24
(B 12 5 a25
(B 12 7 (B 6 1 a26
(B 6 2 a27
(B 6 3 a28
(B 6 4 a29
(B 6 5 a30
(B 6 8 a31
(B 6 9 a32
(B 6 10 a33
(B 6 11 a34
(B 6 12 a35
(B 6 13 a36
(X 6))))))))))))
(B 12 8 a37
(B 12 9 a38
(B 12 10 a39
(B 12 11 a40
(B 12 13 a41
(X 12))))))))))))
(B 2 6 a42
(B 2 7 a43
(B 2 8 a44
(B 2 9 a45
(B 2 10 a46
(B 2 11 a47
(B 2 12 (B 5 0 a48
(B 5 1 a49
(B 5 2 a50
(B 5 3 a51
(B 5 4 a52
(B 5 7 a53
(B 5 8 a54
(B 5 9 a55
(B 5 10 a56
(B 5 11 a57
(B 5 13 a58
(X 5))))))))))))
(B 2 13 a59
(X 2))))))))))))
(B 7 4 a6
(B 7 5 a60
(B 7 6 a61
(B 7 8 a62
(B 7 9 a63
(B 7 10 a64
(B 7 11 a65
(B 7 12 a66
(B 7 13 a67
(X 7))))))))))))
(B 10 5 a68
(B 10 6 a69
(B 10 7 a70
(B 10 8 a71
(B 10 9 a72
(B 10 11 a73
(B 10 12 a74
(B 10 13 a75
(X 10))))))))))))
(B 4 5 a76
(B 4 7 a77
(B 4 8 (B 1 0 a78
(B 1 3 a79
(B 1 4 (B 7 0 a80
(B 7 3 a81
(B 7 4 a6
(B 7 5 a82
(B 7 6 a83
(B 7 8 (B 10 0 a84
(B 10 1 a85
(B 10 4 a86
(B 10 5 a87
(B 10 6 a88
(B 10 7 a89
(B 10 8 a90
(B 10 9 a91
(B 10 11 a92
(B 10 12 a93
(B 10 13 a94
(X 10))))))))))))
(B 7 9 a95
(B 7 10 a96
(B 7 11 a97
(B 7 12 a98
(B 7 13 a99
(X 7))))))))))))
(B 1 5 a100
(B 1 6 a101
(B 1 7 a102
(B 1 9 a103
(B 1 10 a104
(B 1 11 a105
(B 1 12 a106
(B 1 13 a107
(X 1))))))))))))
(B 4 9 (B 8 0 a108
(B 8 1 a109
(B 8 3 a110
(B 8 4 (B 7 0 a111
(B 7 3 a112
(B 7 4 a6
(B 7 5 a113
(B 7 6 a114
(B 7 8 a115
(B 7 9 (B 10 0 a84
(B 10 1 a116
(B 10 4 a117
(B 10 5 a118
(B 10 6 a119
(B 10 7 a120
(B 10 8 a121
(B 10 9 a122
(B 10 11 a123
(B 10 12 a124
(B 10 13 a125
(X 10))))))))))))
(B 7 10 (B 10 0 a126
(B 10 1 a116
(B 10 4 a117
(B 10 5 a118
(B 10 6 a127
(B 10 7 a128
(B 10 8 a121
(B 10 9 a122
(B 10 11 a123
(B 10 12 a124
(B 10 13 a125
(X 10))))))))))))
(B 7 11 a129
(B 7 12 a130
(B 7 13 a131
(X 7))))))))))))
(B 8 5 a132
(B 8 6 a133
(B 8 7 a134
(B 8 10 (B 10 0 a135
(B 10 1 a136
(B 10 4 a117
(B 10 5 a118
(B 10 6 a137
(B 10 7 a138
(B 10 8 a139
(B 10 9 a122
(B 10 11 a123
(B 10 12 a124
(B 10 13 a140
(X 10))))))))))))
(B 8 11 a141
(B 8 12 a142
(B 8 13 a143
(X 8))))))))))))
(B 4 10 a144
(B 4 11 a145
(B 4 12 a146
(B 4 13 (B 7 0 a147
(B 7 3 a148
(B 7 4 a6
(B 7 5 a149
(B 7 6 a150
(B 7 8 a151
(B 7 9 a152
(B 7 10 a153
(B 7 11 a154
(B 7 12 a155
(B 7 13 (B 0 1 a156
(B 0 2 a157
(B 0 3 a158
(B 0 4 (B 6 1 a159
(B 6 2 a160
(B 6 3 a161
(B 6 4 a29
(B 6 5 a30
(B 6 8 a162
(B 6 9 a163
(B 6 10 a164
(B 6 11 a34
(B 6 12 a35
(B 6 13 (B 10 0 a84
(B 10 1 a165
(B 10 4 a36
(B 10 5 a166
(B 10 6 a167
(B 10 7 T1
(B 10 8 a218
(B 10 9 a219
(B 10 11 a220
(B 10 12 a221
(B 10 13 a222
(X 10))))))))))))
(X 6))))))))))))
(B 0 5 a223
(B 0 6 a224
(B 0 8 a225
(B 0 9 a226
(B 0 10 a227
(B 0 11 a228
(B 0 12 a229
(X 0))))))))))))
(X 7))))))))))))
(X 4))))))))))))

def T3 : Tr :=
(B 9 0 a395
(B 9 1 a396
(B 9 2 (B 13 0 a397
(B 13 2 a398
(B 13 3 a399
(B 13 4 a400
(B 13 5 a401
(B 13 6 a402
(B 13 8 (B 1 0 a403
(B 1 3 a404
(B 1 4 a405
(B 1 5 a406
(B 1 6 a407
(B 1 7 a408
(B 1 9 a409
(B 1 10 a410
(B 1 11 a411
(B 1 12 a412
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a414
(B 8 1 a415
(B 8 3 a416
(B 8 4 a417
(B 8 5 a418
(B 8 6 a419
(B 8 7 a420
(B 8 10 a421
(B 8 11 a422
(B 8 12 a423
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a425
(B 13 11 a426
(B 13 12 a427
(X 13))))))))))))
(B 9 4 a428
(B 9 5 a429
(B 9 6 a430
(B 9 7 (B 13 0 a397
(B 13 2 a398
(B 13 3 a431
(B 13 4 a400
(B 13 5 a401
(B 13 6 a402
(B 13 8 (B 1 0 a403
(B 1 3 a404
(B 1 4 a405
(B 1 5 a406
(B 1 6 a407
(B 1 7 a408
(B 1 9 a409
(B 1 10 a410
(B 1 11 a411
(B 1 12 a412
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a432
(B 8 1 a433
(B 8 3 a434
(B 8 4 a417
(B 8 5 a435
(B 8 6 a436
(B 8 7 a437
(B 8 10 a438
(B 8 11 a439
(B 8 12 a440
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a425
(B 13 11 a426
(B 13 12 a427
(X 13))))))))))))
(B 9 8 a441
(B 9 11 a442
(B 9 12 a443
(B 9 13 a444
(X 9))))))))))))

def T4 : Tr :=
(B 4 1 (B 7 0 a249
(B 7 3 a250
(B 7 4 a251
(B 7 5 a252
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 a258
(B 7 13 a259
(X 7))))))))))))
(B 4 2 a260
(B 4 3 (B 10 0 a261
(B 10 1 a262
(B 10 4 (B 7 0 a263
(B 7 3 (B 2 0 a19
(B 2 1 a20
(B 2 4 (B 12 0 a264
(B 12 1 a265
(B 12 2 a266
(B 12 3 a24
(B 12 5 a267
(B 12 7 (B 6 1 a268
(B 6 2 a27
(B 6 3 a269
(B 6 4 a270
(B 6 5 a271
(B 6 8 a272
(B 6 9 a273
(B 6 10 a274
(B 6 11 a275
(B 6 12 a276
(B 6 13 a277
(X 6))))))))))))
(B 12 8 a278
(B 12 9 a279
(B 12 10 a280
(B 12 11 a281
(B 12 13 a282
(X 12))))))))))))
(B 2 6 a42
(B 2 7 a43
(B 2 8 a44
(B 2 9 a45
(B 2 10 a46
(B 2 11 a47
(B 2 12 (B 5 0 a283
(B 5 1 a49
(B 5 2 a284
(B 5 3 a51
(B 5 4 a52
(B 5 7 a53
(B 5 8 a54
(B 5 9 a55
(B 5 10 a56
(B 5 11 a57
(B 5 13 a58
(X 5))))))))))))
(B 2 13 a59
(X 2))))))))))))
(B 7 4 a251
(B 7 5 a285
(B 7 6 a286
(B 7 8 a287
(B 7 9 a288
(B 7 10 a289
(B 7 11 a290
(B 7 12 a291
(B 7 13 a292
(X 7))))))))))))
(B 10 5 a293
(B 10 6 a294
(B 10 7 a295
(B 10 8 a296
(B 10 9 a297
(B 10 11 a298
(B 10 12 a299
(B 10 13 a300
(X 10))))))))))))
(B 4 5 a301
(B 4 7 a302
(B 4 8 (B 1 0 a303
(B 1 3 a304
(B 1 4 (B 7 0 a305
(B 7 3 a306
(B 7 4 a251
(B 7 5 a307
(B 7 6 a308
(B 7 8 (B 10 0 a309
(B 10 1 a310
(B 10 4 a311
(B 10 5 a312
(B 10 6 a313
(B 10 7 a314
(B 10 8 a315
(B 10 9 a316
(B 10 11 a317
(B 10 12 a318
(B 10 13 a319
(X 10))))))))))))
(B 7 9 a320
(B 7 10 a321
(B 7 11 a322
(B 7 12 a323
(B 7 13 a324
(X 7))))))))))))
(B 1 5 a325
(B 1 6 a326
(B 1 7 a327
(B 1 9 a328
(B 1 10 a329
(B 1 11 a330
(B 1 12 a331
(B 1 13 a332
(X 1))))))))))))
(B 4 9 (B 8 0 a333
(B 8 1 a334
(B 8 3 a335
(B 8 4 (B 7 0 a336
(B 7 3 a337
(B 7 4 a251
(B 7 5 a338
(B 7 6 a339
(B 7 8 a340
(B 7 9 (B 10 0 a309
(B 10 1 a341
(B 10 4 a342
(B 10 5 a343
(B 10 6 a344
(B 10 7 a345
(B 10 8 a346
(B 10 9 a347
(B 10 11 a348
(B 10 12 a349
(B 10 13 a350
(X 10))))))))))))
(B 7 10 (B 10 0 a351
(B 10 1 a341
(B 10 4 a342
(B 10 5 a343
(B 10 6 a352
(B 10 7 a353
(B 10 8 a346
(B 10 9 a347
(B 10 11 a348
(B 10 12 a349
(B 10 13 a350
(X 10))))))))))))
(B 7 11 a354
(B 7 12 a355
(B 7 13 a356
(X 7))))))))))))
(B 8 5 a357
(B 8 6 a358
(B 8 7 a359
(B 8 10 (B 10 0 a360
(B 10 1 a361
(B 10 4 a342
(B 10 5 a343
(B 10 6 a362
(B 10 7 a363
(B 10 8 a364
(B 10 9 a347
(B 10 11 a348
(B 10 12 a349
(B 10 13 a365
(X 10))))))))))))
(B 8 11 a366
(B 8 12 a367
(B 8 13 a368
(X 8))))))))))))
(B 4 10 a369
(B 4 11 a370
(B 4 12 a247
(B 4 13 (B 7 0 a371
(B 7 3 a372
(B 7 4 a251
(B 7 5 a373
(B 7 6 a374
(B 7 8 a375
(B 7 9 a376
(B 7 10 a377
(B 7 11 a378
(B 7 12 a379
(B 7 13 (B 0 1 a380
(B 0 2 a381
(B 0 3 a382
(B 0 4 (B 6 1 a383
(B 6 2 a384
(B 6 3 a385
(B 6 4 a386
(B 6 5 a271
(B 6 8 a387
(B 6 9 a388
(B 6 10 a389
(B 6 11 a390
(B 6 12 a276
(B 6 13 (B 10 0 a309
(B 10 1 a391
(B 10 4 a392
(B 10 5 a393
(B 10 6 a394
(B 10 7 T3
(B 10 8 a445
(B 10 9 a446
(B 10 11 a447
(B 10 12 a448
(B 10 13 a449
(X 10))))))))))))
(X 6))))))))))))
(B 0 5 a450
(B 0 6 a451
(B 0 8 a452
(B 0 9 a453
(B 0 10 a454
(B 0 11 a455
(B 0 12 a456
(X 0))))))))))))
(X 7))))))))))))
(X 4))))))))))))

def T5 : Tr :=
(B 9 0 a395
(B 9 1 a396
(B 9 2 (B 13 0 a397
(B 13 2 a492
(B 13 3 a399
(B 13 4 a400
(B 13 5 a493
(B 13 6 a494
(B 13 8 (B 1 0 a403
(B 1 3 a495
(B 1 4 a405
(B 1 5 a406
(B 1 6 a407
(B 1 7 a408
(B 1 9 a496
(B 1 10 a497
(B 1 11 a411
(B 1 12 a412
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a414
(B 8 1 a415
(B 8 3 a498
(B 8 4 a417
(B 8 5 a418
(B 8 6 a419
(B 8 7 a420
(B 8 10 a499
(B 8 11 a422
(B 8 12 a423
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a500
(B 13 11 a501
(B 13 12 a427
(X 13))))))))))))
(B 9 4 a428
(B 9 5 a502
(B 9 6 a503
(B 9 7 (B 13 0 a397
(B 13 2 a492
(B 13 3 a431
(B 13 4 a400
(B 13 5 a493
(B 13 6 a494
(B 13 8 (B 1 0 a403
(B 1 3 a495
(B 1 4 a405
(B 1 5 a406
(B 1 6 a407
(B 1 7 a408
(B 1 9 a496
(B 1 10 a497
(B 1 11 a411
(B 1 12 a412
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a432
(B 8 1 a433
(B 8 3 a504
(B 8 4 a417
(B 8 5 a435
(B 8 6 a436
(B 8 7 a437
(B 8 10 a438
(B 8 11 a439
(B 8 12 a440
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a500
(B 13 11 a501
(B 13 12 a427
(X 13))))))))))))
(B 9 8 a441
(B 9 11 a505
(B 9 12 a443
(B 9 13 a444
(X 9))))))))))))

def T6 : Tr :=
(B 4 1 (B 7 0 a249
(B 7 3 a457
(B 7 4 a251
(B 7 5 a252
(B 7 6 a253
(B 7 8 a458
(B 7 9 a459
(B 7 10 a460
(B 7 11 a257
(B 7 12 a258
(B 7 13 a259
(X 7))))))))))))
(B 4 2 a461
(B 4 3 (B 7 0 a263
(B 7 3 a462
(B 7 4 a251
(B 7 5 a285
(B 7 6 a286
(B 7 8 a463
(B 7 9 a464
(B 7 10 a465
(B 7 11 a290
(B 7 12 a291
(B 7 13 a292
(X 7))))))))))))
(B 4 5 a466
(B 4 7 a77
(B 4 8 (B 7 0 a305
(B 7 3 a467
(B 7 4 a251
(B 7 5 a307
(B 7 6 a308
(B 7 8 a468
(B 7 9 a469
(B 7 10 a470
(B 7 11 a322
(B 7 12 a323
(B 7 13 a324
(X 7))))))))))))
(B 4 9 (B 7 0 a336
(B 7 3 a471
(B 7 4 a251
(B 7 5 a338
(B 7 6 a339
(B 7 8 a472
(B 7 9 a473
(B 7 10 a474
(B 7 11 a354
(B 7 12 a355
(B 7 13 a356
(X 7))))))))))))
(B 4 10 a475
(B 4 11 a476
(B 4 12 a247
(B 4 13 (B 0 1 a477
(B 0 2 a478
(B 0 3 a479
(B 0 4 (B 7 0 a371
(B 7 3 a480
(B 7 4 a251
(B 7 5 a373
(B 7 6 a374
(B 7 8 a481
(B 7 9 a482
(B 7 10 a483
(B 7 11 a378
(B 7 12 a379
(B 7 13 (B 6 1 a383
(B 6 2 a484
(B 6 3 a385
(B 6 4 a485
(B 6 5 a486
(B 6 8 a387
(B 6 9 a388
(B 6 10 a487
(B 6 11 a488
(B 6 12 a489
(B 6 13 (B 10 0 a309
(B 10 1 a391
(B 10 4 a392
(B 10 5 a490
(B 10 6 a491
(B 10 7 T5
(B 10 8 a445
(B 10 9 a446
(B 10 11 a506
(B 10 12 a448
(B 10 13 a449
(X 10))))))))))))
(X 6))))))))))))
(X 7))))))))))))
(B 0 5 a507
(B 0 6 a451
(B 0 8 a508
(B 0 9 a509
(B 0 10 a510
(B 0 11 a511
(B 0 12 a512
(X 0))))))))))))
(X 4))))))))))))

def T7 : Tr :=
(B 9 0 a168
(B 9 1 a169
(B 9 2 (B 13 0 a170
(B 13 2 a171
(B 13 3 a172
(B 13 4 a173
(B 13 5 a174
(B 13 6 a175
(B 13 8 (B 1 0 a176
(B 1 3 a177
(B 1 4 a178
(B 1 5 a179
(B 1 6 a180
(B 1 7 a181
(B 1 9 a182
(B 1 10 a183
(B 1 11 a184
(B 1 12 a185
(B 1 13 a186
(X 1))))))))))))
(B 13 9 (B 8 0 a187
(B 8 1 a188
(B 8 3 a189
(B 8 4 a190
(B 8 5 a191
(B 8 6 a192
(B 8 7 a193
(B 8 10 a194
(B 8 11 a195
(B 8 12 a196
(B 8 13 a197
(X 8))))))))))))
(B 13 10 a198
(B 13 11 a199
(B 13 12 a200
(X 13))))))))))))
(B 9 4 a201
(B 9 5 a202
(B 9 6 a203
(B 9 7 (B 13 0 a170
(B 13 2 a171
(B 13 3 a204
(B 13 4 a173
(B 13 5 a174
(B 13 6 a175
(B 13 8 (B 1 0 a176
(B 1 3 a177
(B 1 4 a178
(B 1 5 a179
(B 1 6 a180
(B 1 7 a181
(B 1 9 a182
(B 1 10 a183
(B 1 11 a184
(B 1 12 a185
(B 1 13 a186
(X 1))))))))))))
(B 13 9 (B 8 0 a205
(B 8 1 a206
(B 8 3 a207
(B 8 4 a190
(B 8 5 a208
(B 8 6 a209
(B 8 7 a210
(B 8 10 a211
(B 8 11 a212
(B 8 12 a213
(B 8 13 a197
(X 8))))))))))))
(B 13 10 a198
(B 13 11 a199
(B 13 12 a200
(X 13))))))))))))
(B 9 8 a214
(B 9 11 a215
(B 9 12 a216
(B 9 13 a217
(X 9))))))))))))

def T8 : Tr :=
(B 4 1 (B 7 0 a4
(B 7 3 a5
(B 7 4 a6
(B 7 5 a7
(B 7 6 a8
(B 7 8 a9
(B 7 9 a10
(B 7 10 a11
(B 7 11 a12
(B 7 12 a13
(B 7 13 a14
(X 7))))))))))))
(B 4 2 a15
(B 4 3 (B 7 0 a18
(B 7 3 a532
(B 7 4 a6
(B 7 5 a60
(B 7 6 a61
(B 7 8 a533
(B 7 9 a534
(B 7 10 a535
(B 7 11 a65
(B 7 12 a66
(B 7 13 a67
(X 7))))))))))))
(B 4 5 a76
(B 4 7 a77
(B 4 8 (B 7 0 a80
(B 7 3 a81
(B 7 4 a6
(B 7 5 a82
(B 7 6 a83
(B 7 8 a536
(B 7 9 a95
(B 7 10 a96
(B 7 11 a97
(B 7 12 a98
(B 7 13 a99
(X 7))))))))))))
(B 4 9 (B 7 0 a111
(B 7 3 a112
(B 7 4 a6
(B 7 5 a113
(B 7 6 a114
(B 7 8 a537
(B 7 9 a538
(B 7 10 a539
(B 7 11 a129
(B 7 12 a130
(B 7 13 a131
(X 7))))))))))))
(B 4 10 a144
(B 4 11 a145
(B 4 12 a146
(B 4 13 (B 0 1 a477
(B 0 2 a540
(B 0 3 a479
(B 0 4 (B 7 0 a147
(B 7 3 a148
(B 7 4 a6
(B 7 5 a149
(B 7 6 a150
(B 7 8 a151
(B 7 9 a152
(B 7 10 a153
(B 7 11 a154
(B 7 12 a155
(B 7 13 (B 6 1 a159
(B 6 2 a541
(B 6 3 a161
(B 6 4 a29
(B 6 5 a30
(B 6 8 a162
(B 6 9 a163
(B 6 10 a542
(B 6 11 a34
(B 6 12 a35
(B 6 13 (B 10 0 a84
(B 10 1 a165
(B 10 4 a36
(B 10 5 a166
(B 10 6 a167
(B 10 7 T7
(B 10 8 a218
(B 10 9 a219
(B 10 11 a220
(B 10 12 a221
(B 10 13 a222
(X 10))))))))))))
(X 6))))))))))))
(X 7))))))))))))
(B 0 5 a223
(B 0 6 a224
(B 0 8 a508
(B 0 9 a509
(B 0 10 a543
(B 0 11 a544
(B 0 12 a229
(X 0))))))))))))
(X 4))))))))))))

def T9 : Tr :=
(B 6 1 a555
(B 6 2 a556
(B 6 3 (B 12 0 a557
(B 12 1 a558
(B 12 2 a559
(B 12 3 (B 2 0 a560
(B 2 1 a561
(B 2 4 a562
(B 2 6 a563
(B 2 7 a564
(B 2 8 a565
(B 2 9 a566
(B 2 10 a567
(B 2 11 a568
(B 2 12 (B 5 0 a569
(B 5 1 a570
(B 5 2 a571
(B 5 3 a572
(B 5 4 a573
(B 5 7 a574
(B 5 8 a575
(B 5 9 a576
(B 5 10 a577
(B 5 11 a578
(B 5 13 a579
(X 5))))))))))))
(B 2 13 a580
(X 2))))))))))))
(B 12 5 a581
(B 12 7 a582
(B 12 8 a583
(B 12 9 a584
(B 12 10 a585
(B 12 11 a586
(B 12 13 a587
(X 12))))))))))))
(B 6 4 a588
(B 6 5 a589
(B 6 8 a590
(B 6 9 a591
(B 6 10 a592
(B 6 11 (B 12 0 a593
(B 12 1 a594
(B 12 2 a595
(B 12 3 a596
(B 12 5 a597
(B 12 7 a598
(B 12 8 a599
(B 12 9 a600
(B 12 10 a601
(B 12 11 (B 2 0 a602
(B 2 1 a603
(B 2 4 a604
(B 2 6 a605
(B 2 7 a606
(B 2 8 a607
(B 2 9 a608
(B 2 10 a609
(B 2 11 a610
(B 2 12 (B 5 0 a611
(B 5 1 a612
(B 5 2 a613
(B 5 3 a614
(B 5 4 a573
(B 5 7 a615
(B 5 8 a616
(B 5 9 a617
(B 5 10 a618
(B 5 11 a619
(B 5 13 a620
(X 5))))))))))))
(B 2 13 a621
(X 2))))))))))))
(B 12 13 a622
(X 12))))))))))))
(B 6 12 a623
(B 6 13 a624
(X 6))))))))))))

def T10 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 7 0 a627
(B 7 3 a250
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a633
(B 12 8 a634
(B 12 9 a635
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a610
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a654
(B 5 8 a655
(B 5 9 a656
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 4 a661
(B 9 5 a662
(B 9 6 a663
(B 9 7 (B 7 0 a627
(B 7 3 a250
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a633
(B 12 8 a634
(B 12 9 a664
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a610
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a654
(B 5 8 a655
(B 5 9 a666
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 8 a667
(B 9 11 a668
(B 9 12 a669
(B 9 13 a670
(X 9))))))))))))

def T11 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 7 0 a676
(B 7 3 a250
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a677
(B 12 8 a634
(B 12 9 a635
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a678
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a679
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a680
(B 5 8 a655
(B 5 9 a656
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 4 a682
(B 9 5 a683
(B 9 6 a684
(B 9 7 (B 7 0 a676
(B 7 3 a250
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a677
(B 12 8 a634
(B 12 9 a664
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a678
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a679
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a680
(B 5 8 a655
(B 5 9 a666
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 8 a685
(B 9 11 a668
(B 9 12 a686
(B 9 13 a687
(X 9))))))))))))

def T12 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 12 0 a700
(B 12 1 a701
(B 12 2 a702
(B 12 3 (B 7 0 a703
(B 7 3 a250
(B 7 4 a631
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a562
(B 2 6 a563
(B 2 7 a704
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a705
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a706
(B 7 8 a707
(B 7 9 a708
(B 7 10 a709
(B 7 11 a710
(B 7 12 a711
(B 7 13 a712
(X 7))))))))))))
(B 12 5 a713
(B 12 7 a714
(B 12 8 a715
(B 12 9 (B 2 0 a716
(B 2 1 a717
(B 2 4 a718
(B 2 6 a719
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a703
(B 7 3 a721
(B 7 4 a635
(B 7 5 a645
(B 7 6 a722
(B 7 8 a723
(B 7 9 a255
(B 7 10 a724
(B 7 11 a725
(B 7 12 a726
(B 7 13 a727
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a729
(B 5 1 a730
(B 5 2 a731
(B 5 3 a572
(B 5 4 a573
(B 5 7 a732
(B 5 8 a733
(B 5 9 a734
(B 5 10 a735
(B 5 11 a736
(B 5 13 a737
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 12 10 a739
(B 12 11 a740
(B 12 13 a741
(X 12))))))))))))
(B 9 4 a742
(B 9 5 a743
(B 9 6 a744
(B 9 7 (B 12 0 a700
(B 12 1 a701
(B 12 2 a702
(B 12 3 (B 7 0 a745
(B 7 3 a250
(B 7 4 a631
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a562
(B 2 6 a563
(B 2 7 a704
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a705
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a706
(B 7 8 a707
(B 7 9 a746
(B 7 10 a709
(B 7 11 a710
(B 7 12 a747
(B 7 13 a712
(X 7))))))))))))
(B 12 5 a713
(B 12 7 a714
(B 12 8 a715
(B 12 9 (B 2 0 a716
(B 2 1 a717
(B 2 4 a718
(B 2 6 a719
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a745
(B 7 3 a748
(B 7 4 a664
(B 7 5 a665
(B 7 6 a749
(B 7 8 a750
(B 7 9 a255
(B 7 10 a751
(B 7 11 a752
(B 7 12 a753
(B 7 13 a754
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a729
(B 5 1 a730
(B 5 2 a731
(B 5 3 a572
(B 5 4 a573
(B 5 7 a732
(B 5 8 a733
(B 5 9 a734
(B 5 10 a735
(B 5 11 a736
(B 5 13 a737
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 12 10 a739
(B 12 11 a740
(B 12 13 a741
(X 12))))))))))))
(B 9 8 a755
(B 9 11 a668
(B 9 12 a756
(B 9 13 a757
(X 9))))))))))))

def T13 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 12 0 a700
(B 12 1 a701
(B 12 2 a702
(B 12 3 (B 7 0 a703
(B 7 3 a250
(B 7 4 a631
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a562
(B 2 6 a563
(B 2 7 a704
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a705
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a706
(B 7 8 a707
(B 7 9 a708
(B 7 10 a709
(B 7 11 a710
(B 7 12 a711
(B 7 13 a712
(X 7))))))))))))
(B 12 5 a713
(B 12 7 a714
(B 12 8 a715
(B 12 9 (B 2 0 a716
(B 2 1 a717
(B 2 4 a718
(B 2 6 a719
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a703
(B 7 3 a721
(B 7 4 a635
(B 7 5 a645
(B 7 6 a722
(B 7 8 a723
(B 7 9 a255
(B 7 10 a724
(B 7 11 a725
(B 7 12 a726
(B 7 13 a727
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a729
(B 5 1 a730
(B 5 2 a731
(B 5 3 a572
(B 5 4 a573
(B 5 7 a732
(B 5 8 a733
(B 5 9 a734
(B 5 10 a735
(B 5 11 a736
(B 5 13 a737
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 12 10 a739
(B 12 11 a740
(B 12 13 a741
(X 12))))))))))))
(B 9 4 a742
(B 9 5 a743
(B 9 6 a744
(B 9 7 (B 12 0 a700
(B 12 1 a701
(B 12 2 a702
(B 12 3 (B 7 0 a745
(B 7 3 a250
(B 7 4 a631
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a562
(B 2 6 a563
(B 2 7 a704
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a705
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a706
(B 7 8 a707
(B 7 9 a746
(B 7 10 a709
(B 7 11 a710
(B 7 12 a747
(B 7 13 a712
(X 7))))))))))))
(B 12 5 a713
(B 12 7 a714
(B 12 8 a715
(B 12 9 (B 2 0 a716
(B 2 1 a717
(B 2 4 a718
(B 2 6 a719
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a745
(B 7 3 a748
(B 7 4 a664
(B 7 5 a665
(B 7 6 a749
(B 7 8 a750
(B 7 9 a255
(B 7 10 a751
(B 7 11 a752
(B 7 12 a753
(B 7 13 a754
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a729
(B 5 1 a730
(B 5 2 a731
(B 5 3 a572
(B 5 4 a573
(B 5 7 a732
(B 5 8 a733
(B 5 9 a734
(B 5 10 a735
(B 5 11 a736
(B 5 13 a737
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 12 10 a739
(B 12 11 a740
(B 12 13 a741
(X 12))))))))))))
(B 9 8 a755
(B 9 11 a668
(B 9 12 a756
(B 9 13 a757
(X 9))))))))))))

def T14 : Tr :=
(B 6 1 a555
(B 6 2 a541
(B 6 3 (B 12 0 a776
(B 12 1 a777
(B 12 2 a778
(B 12 3 (B 2 0 a779
(B 2 1 a780
(B 2 4 a24
(B 2 6 a781
(B 2 7 a782
(B 2 8 a783
(B 2 9 a784
(B 2 10 a785
(B 2 11 a786
(B 2 12 (B 5 0 a787
(B 5 1 a788
(B 5 2 a789
(B 5 3 a790
(B 5 4 a573
(B 5 7 a791
(B 5 8 a792
(B 5 9 a793
(B 5 10 a794
(B 5 11 a795
(B 5 13 a796
(X 5))))))))))))
(B 2 13 a797
(X 2))))))))))))
(B 12 5 a798
(B 12 7 a799
(B 12 8 a800
(B 12 9 a801
(B 12 10 a802
(B 12 11 a803
(B 12 13 a804
(X 12))))))))))))
(B 6 4 a805
(B 6 5 a806
(B 6 8 a807
(B 6 9 a808
(B 6 10 a809
(B 6 11 (B 12 0 a810
(B 12 1 a811
(B 12 2 a812
(B 12 3 a813
(B 12 5 a814
(B 12 7 a275
(B 12 8 a815
(B 12 9 a816
(B 12 10 a817
(B 12 11 (B 2 0 a818
(B 2 1 a819
(B 2 4 a40
(B 2 6 a642
(B 2 7 a820
(B 2 8 a821
(B 2 9 a822
(B 2 10 a823
(B 2 11 a610
(B 2 12 (B 5 0 a824
(B 5 1 a825
(B 5 2 a826
(B 5 3 a827
(B 5 4 a573
(B 5 7 a828
(B 5 8 a829
(B 5 9 a830
(B 5 10 a831
(B 5 11 a832
(B 5 13 a833
(X 5))))))))))))
(B 2 13 a834
(X 2))))))))))))
(B 12 13 a835
(X 12))))))))))))
(B 6 12 a836
(B 6 13 a837
(X 6))))))))))))

def T15 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 7 0 a627
(B 7 3 a250
(B 7 4 (B 12 0 a839
(B 12 1 a840
(B 12 2 a841
(B 12 3 a842
(B 12 5 a843
(B 12 7 a633
(B 12 8 a844
(B 12 9 a845
(B 12 10 a846
(B 12 11 a847
(B 12 13 a848
(X 12))))))))))))
(B 7 5 (B 2 0 a849
(B 2 1 a850
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a851
(B 2 9 a852
(B 2 10 a853
(B 2 11 a610
(B 2 12 a647
(B 2 13 a854
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a855
(B 5 1 a856
(B 5 2 a857
(B 5 3 a858
(B 5 4 a653
(B 5 7 a654
(B 5 8 a859
(B 5 9 a860
(B 5 10 a861
(B 5 11 a862
(B 5 13 a863
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 4 a661
(B 9 5 a662
(B 9 6 a663
(B 9 7 (B 7 0 a627
(B 7 3 a250
(B 7 4 (B 12 0 a839
(B 12 1 a840
(B 12 2 a841
(B 12 3 a842
(B 12 5 a843
(B 12 7 a633
(B 12 8 a844
(B 12 9 a864
(B 12 10 a846
(B 12 11 a847
(B 12 13 a848
(X 12))))))))))))
(B 7 5 (B 2 0 a849
(B 2 1 a850
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a851
(B 2 9 a865
(B 2 10 a853
(B 2 11 a610
(B 2 12 a647
(B 2 13 a854
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a855
(B 5 1 a856
(B 5 2 a857
(B 5 3 a858
(B 5 4 a653
(B 5 7 a654
(B 5 8 a859
(B 5 9 a866
(B 5 10 a861
(B 5 11 a862
(B 5 13 a863
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 8 a867
(B 9 11 a668
(B 9 12 a669
(B 9 13 a868
(X 9))))))))))))

def T16 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 7 0 a676
(B 7 3 a250
(B 7 4 (B 12 0 a872
(B 12 1 a873
(B 12 2 a874
(B 12 3 a842
(B 12 5 a875
(B 12 7 a876
(B 12 8 a844
(B 12 9 a845
(B 12 10 a877
(B 12 11 a878
(B 12 13 a879
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a641
(B 2 6 a642
(B 2 7 a882
(B 2 8 a851
(B 2 9 a852
(B 2 10 a883
(B 2 11 a884
(B 2 12 a647
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a886
(B 5 1 a887
(B 5 2 a888
(B 5 3 a858
(B 5 4 a653
(B 5 7 a889
(B 5 8 a859
(B 5 9 a860
(B 5 10 a890
(B 5 11 a891
(B 5 13 a892
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 4 a893
(B 9 5 a894
(B 9 6 a895
(B 9 7 (B 7 0 a676
(B 7 3 a250
(B 7 4 (B 12 0 a872
(B 12 1 a873
(B 12 2 a874
(B 12 3 a842
(B 12 5 a875
(B 12 7 a876
(B 12 8 a844
(B 12 9 a864
(B 12 10 a877
(B 12 11 a878
(B 12 13 a879
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a641
(B 2 6 a642
(B 2 7 a882
(B 2 8 a851
(B 2 9 a865
(B 2 10 a883
(B 2 11 a884
(B 2 12 a647
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a254
(B 7 9 a255
(B 7 10 a256
(B 7 11 a257
(B 7 12 (B 5 0 a886
(B 5 1 a887
(B 5 2 a888
(B 5 3 a858
(B 5 4 a653
(B 5 7 a889
(B 5 8 a859
(B 5 9 a866
(B 5 10 a890
(B 5 11 a891
(B 5 13 a892
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 8 a896
(B 9 11 a668
(B 9 12 a897
(B 9 13 a898
(X 9))))))))))))

def T17 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a703
(B 7 3 a250
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a641
(B 2 6 a781
(B 2 7 a914
(B 2 8 a915
(B 2 9 a852
(B 2 10 a916
(B 2 11 a917
(B 2 12 a647
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a919
(B 7 8 a920
(B 7 9 a255
(B 7 10 a256
(B 7 11 a921
(B 7 12 a711
(B 7 13 a922
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a703
(B 7 3 a927
(B 7 4 a845
(B 7 5 a852
(B 7 6 a253
(B 7 8 a928
(B 7 9 a255
(B 7 10 a929
(B 7 11 a930
(B 7 12 a931
(B 7 13 a922
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a790
(B 5 4 a573
(B 5 7 a935
(B 5 8 a936
(B 5 9 a937
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 9 4 a944
(B 9 5 a945
(B 9 6 a946
(B 9 7 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a745
(B 7 3 a250
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a641
(B 2 6 a781
(B 2 7 a914
(B 2 8 a915
(B 2 9 a865
(B 2 10 a916
(B 2 11 a917
(B 2 12 a647
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a919
(B 7 8 a920
(B 7 9 a255
(B 7 10 a256
(B 7 11 a921
(B 7 12 a747
(B 7 13 a947
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a745
(B 7 3 a948
(B 7 4 a864
(B 7 5 a865
(B 7 6 a253
(B 7 8 a928
(B 7 9 a255
(B 7 10 a256
(B 7 11 a949
(B 7 12 a950
(B 7 13 a947
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a790
(B 5 4 a573
(B 5 7 a935
(B 5 8 a936
(B 5 9 a937
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 9 8 a951
(B 9 11 a668
(B 9 12 a952
(B 9 13 a953
(X 9))))))))))))

def T18 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a703
(B 7 3 a250
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a641
(B 2 6 a781
(B 2 7 a914
(B 2 8 a915
(B 2 9 a852
(B 2 10 a916
(B 2 11 a917
(B 2 12 a647
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a919
(B 7 8 a920
(B 7 9 a255
(B 7 10 a256
(B 7 11 a921
(B 7 12 a711
(B 7 13 a922
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a703
(B 7 3 a927
(B 7 4 a845
(B 7 5 a852
(B 7 6 a253
(B 7 8 a928
(B 7 9 a255
(B 7 10 a929
(B 7 11 a930
(B 7 12 a931
(B 7 13 a922
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a790
(B 5 4 a573
(B 5 7 a935
(B 5 8 a936
(B 5 9 a937
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 9 4 a944
(B 9 5 a945
(B 9 6 a946
(B 9 7 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a745
(B 7 3 a250
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a641
(B 2 6 a781
(B 2 7 a914
(B 2 8 a915
(B 2 9 a865
(B 2 10 a916
(B 2 11 a917
(B 2 12 a647
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a919
(B 7 8 a920
(B 7 9 a255
(B 7 10 a256
(B 7 11 a921
(B 7 12 a747
(B 7 13 a947
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a745
(B 7 3 a948
(B 7 4 a864
(B 7 5 a865
(B 7 6 a253
(B 7 8 a928
(B 7 9 a255
(B 7 10 a256
(B 7 11 a949
(B 7 12 a950
(B 7 13 a947
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a790
(B 5 4 a573
(B 5 7 a935
(B 5 8 a936
(B 5 9 a937
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 9 8 a951
(B 9 11 a668
(B 9 12 a952
(B 9 13 a953
(X 9))))))))))))

def T19 : Tr :=
(B 0 1 (B 10 0 a551
(B 10 1 a552
(B 10 4 a553
(B 10 5 a554
(B 10 6 T9
(B 10 7 (B 6 1 T10
(B 6 2 a556
(B 6 3 a671
(B 6 4 a588
(B 6 5 a589
(B 6 8 (B 1 0 a672
(B 1 3 a673
(B 1 4 a674
(B 1 5 a675
(B 1 6 T11
(B 1 7 a688
(B 1 9 a689
(B 1 10 a690
(B 1 11 a691
(B 1 12 a692
(B 1 13 a693
(X 1))))))))))))
(B 6 9 (B 8 0 a694
(B 8 1 a695
(B 8 3 a696
(B 8 4 a697
(B 8 5 a698
(B 8 6 (B 1 0 a672
(B 1 3 a699
(B 1 4 a674
(B 1 5 a675
(B 1 6 T12
(B 1 7 a758
(B 1 9 T13
(B 1 10 a759
(B 1 11 a760
(B 1 12 a692
(B 1 13 a693
(X 1))))))))))))
(B 8 7 a761
(B 8 10 a762
(B 8 11 a763
(B 8 12 a764
(B 8 13 a765
(X 8))))))))))))
(B 6 10 a766
(B 6 11 a767
(B 6 12 a623
(B 6 13 a624
(X 6))))))))))))
(B 10 8 a768
(B 10 9 a769
(B 10 11 a770
(B 10 12 a771
(B 10 13 a772
(X 10))))))))))))
(B 0 2 a773
(B 0 3 a774
(B 0 4 (B 10 0 a309
(B 10 1 a775
(B 10 4 a553
(B 10 5 a554
(B 10 6 T14
(B 10 7 (B 6 1 T15
(B 6 2 a541
(B 6 3 a869
(B 6 4 a805
(B 6 5 a806
(B 6 8 (B 1 0 a870
(B 1 3 a871
(B 1 4 a674
(B 1 5 a675
(B 1 6 T16
(B 1 7 a899
(B 1 9 a900
(B 1 10 a901
(B 1 11 a902
(B 1 12 a692
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a904
(B 8 1 a905
(B 8 3 a906
(B 8 4 a697
(B 8 5 a698
(B 8 6 (B 1 0 a907
(B 1 3 a908
(B 1 4 a674
(B 1 5 a675
(B 1 6 T17
(B 1 7 a954
(B 1 9 T18
(B 1 10 a955
(B 1 11 a956
(B 1 12 a692
(B 1 13 a957
(X 1))))))))))))
(B 8 7 a958
(B 8 10 a959
(B 8 11 a960
(B 8 12 a764
(B 8 13 a961
(X 8))))))))))))
(B 6 10 a542
(B 6 11 a962
(B 6 12 a836
(B 6 13 a837
(X 6))))))))))))
(B 10 8 a963
(B 10 9 a964
(B 10 11 a770
(B 10 12 a771
(B 10 13 a965
(X 10))))))))))))
(B 0 5 a966
(B 0 6 a967
(B 0 8 a968
(B 0 9 a969
(B 0 10 a970
(B 0 11 a971
(B 0 12 a972
(X 0))))))))))))

def T20 : Tr :=
(B 10 0 a261
(B 10 1 a262
(B 10 4 (B 2 0 a19
(B 2 1 a20
(B 2 4 (B 6 1 a981
(B 6 2 a982
(B 6 3 (B 12 0 a983
(B 12 1 a984
(B 12 2 a985
(B 12 3 a24
(B 12 5 a986
(B 12 7 a269
(B 12 8 a987
(B 12 9 a988
(B 12 10 a989
(B 12 11 a990
(B 12 13 a991
(X 12))))))))))))
(B 6 4 a805
(B 6 5 a806
(B 6 8 a992
(B 6 9 a993
(B 6 10 a994
(B 6 11 (B 12 0 a810
(B 12 1 a811
(B 12 2 a812
(B 12 3 a813
(B 12 5 a814
(B 12 7 a275
(B 12 8 a815
(B 12 9 a816
(B 12 10 a817
(B 12 11 a40
(B 12 13 a835
(X 12))))))))))))
(B 6 12 a836
(B 6 13 a995
(X 6))))))))))))
(B 2 6 a42
(B 2 7 a43
(B 2 8 a44
(B 2 9 a45
(B 2 10 a46
(B 2 11 a996
(B 2 12 (B 5 0 a997
(B 5 1 a49
(B 5 2 (B 6 1 a998
(B 6 2 a999
(B 6 3 a1000
(B 6 4 a1001
(B 6 5 a806
(B 6 8 a1002
(B 6 9 a1003
(B 6 10 a1004
(B 6 11 a826
(B 6 12 a1005
(B 6 13 a1006
(X 6))))))))))))
(B 5 3 a51
(B 5 4 a52
(B 5 7 a1007
(B 5 8 a54
(B 5 9 a55
(B 5 10 a56
(B 5 11 a57
(B 5 13 a58
(X 5))))))))))))
(B 2 13 a59
(X 2))))))))))))
(B 10 5 a1008
(B 10 6 a294
(B 10 7 a295
(B 10 8 a296
(B 10 9 a297
(B 10 11 a298
(B 10 12 a1009
(B 10 13 a300
(X 10))))))))))))

def T21 : Tr :=
(B 6 1 a1041
(B 6 2 a541
(B 6 3 (B 12 0 a776
(B 12 1 a777
(B 12 2 a778
(B 12 3 (B 2 0 a779
(B 2 1 a780
(B 2 4 a24
(B 2 6 a1042
(B 2 7 a782
(B 2 8 a783
(B 2 9 a784
(B 2 10 a785
(B 2 11 a786
(B 2 12 (B 5 0 a787
(B 5 1 a788
(B 5 2 a789
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a791
(B 5 8 a792
(B 5 9 a793
(B 5 10 a794
(B 5 11 a795
(B 5 13 a796
(X 5))))))))))))
(B 2 13 a797
(X 2))))))))))))
(B 12 5 a798
(B 12 7 a799
(B 12 8 a800
(B 12 9 a801
(B 12 10 a802
(B 12 11 a803
(B 12 13 a804
(X 12))))))))))))
(B 6 4 a805
(B 6 5 a806
(B 6 8 a807
(B 6 9 a808
(B 6 10 a809
(B 6 11 (B 12 0 a810
(B 12 1 a811
(B 12 2 a812
(B 12 3 a813
(B 12 5 a814
(B 12 7 a275
(B 12 8 a815
(B 12 9 a816
(B 12 10 a817
(B 12 11 (B 2 0 a818
(B 2 1 a819
(B 2 4 a40
(B 2 6 a1045
(B 2 7 a820
(B 2 8 a821
(B 2 9 a822
(B 2 10 a823
(B 2 11 a1046
(B 2 12 (B 5 0 a824
(B 5 1 a825
(B 5 2 a826
(B 5 3 a827
(B 5 4 a1044
(B 5 7 a828
(B 5 8 a829
(B 5 9 a830
(B 5 10 a831
(B 5 11 a1047
(B 5 13 a833
(X 5))))))))))))
(B 2 13 a834
(X 2))))))))))))
(B 12 13 a835
(X 12))))))))))))
(B 6 12 a836
(B 6 13 a1048
(X 6))))))))))))

def T22 : Tr :=
(B 1 0 a1085
(B 1 3 a1086
(B 1 4 a405
(B 1 5 a1078
(B 1 6 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a1087
(B 7 3 a372
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a1060
(B 2 6 a1042
(B 2 7 a914
(B 2 8 a915
(B 2 9 a1063
(B 2 10 a916
(B 2 11 a917
(B 2 12 a1065
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a1088
(B 7 8 a1089
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1090
(B 7 12 a1091
(B 7 13 a1092
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1087
(B 7 3 a1093
(B 7 4 a845
(B 7 5 a1063
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a376
(B 7 10 a1095
(B 7 11 a1096
(B 7 12 a1097
(B 7 13 a1092
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a935
(B 5 8 a936
(B 5 9 a1098
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 1 7 a1099
(B 1 9 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a1087
(B 7 3 a372
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a1060
(B 2 6 a1042
(B 2 7 a914
(B 2 8 a915
(B 2 9 a1063
(B 2 10 a916
(B 2 11 a917
(B 2 12 a1065
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a1088
(B 7 8 a1089
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1090
(B 7 12 a1091
(B 7 13 a1092
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1087
(B 7 3 a1093
(B 7 4 a845
(B 7 5 a1063
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a376
(B 7 10 a1095
(B 7 11 a1096
(B 7 12 a1097
(B 7 13 a1092
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a935
(B 5 8 a936
(B 5 9 a1098
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 1 10 a1100
(B 1 11 a1101
(B 1 12 a1080
(B 1 13 a1102
(X 1))))))))))))

def T23 : Tr :=
(B 6 1 (B 7 0 a1050
(B 7 3 a372
(B 7 4 (B 12 0 a1051
(B 12 1 a840
(B 12 2 a1052
(B 12 3 a842
(B 12 5 a1053
(B 12 7 a1054
(B 12 8 a844
(B 12 9 a845
(B 12 10 a1055
(B 12 11 a1056
(B 12 13 a1057
(X 12))))))))))))
(B 7 5 (B 2 0 a1058
(B 2 1 a1059
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a1061
(B 2 8 a1062
(B 2 9 a1063
(B 2 10 a1064
(B 2 11 a1046
(B 2 12 a1065
(B 2 13 a1066
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a375
(B 7 9 a376
(B 7 10 a377
(B 7 11 a378
(B 7 12 (B 5 0 a1067
(B 5 1 a1068
(B 5 2 a1069
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1072
(B 5 8 a1073
(B 5 9 a1074
(B 5 10 a1075
(B 5 11 a1076
(B 5 13 a1077
(X 5))))))))))))
(B 7 13 a383
(X 7))))))))))))
(B 6 2 a541
(B 6 3 a869
(B 6 4 a805
(B 6 5 a806
(B 6 8 (B 1 0 a870
(B 1 3 a871
(B 1 4 a405
(B 1 5 a1078
(B 1 6 (B 7 0 a1079
(B 7 3 a372
(B 7 4 (B 12 0 a872
(B 12 1 a873
(B 12 2 a874
(B 12 3 a842
(B 12 5 a875
(B 12 7 a876
(B 12 8 a844
(B 12 9 a845
(B 12 10 a877
(B 12 11 a878
(B 12 13 a879
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a882
(B 2 8 a1062
(B 2 9 a1063
(B 2 10 a883
(B 2 11 a884
(B 2 12 a1065
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a375
(B 7 9 a376
(B 7 10 a377
(B 7 11 a378
(B 7 12 (B 5 0 a886
(B 5 1 a887
(B 5 2 a888
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a889
(B 5 8 a1073
(B 5 9 a1074
(B 5 10 a890
(B 5 11 a891
(B 5 13 a892
(X 5))))))))))))
(B 7 13 a387
(X 7))))))))))))
(B 1 7 a899
(B 1 9 a900
(B 1 10 a901
(B 1 11 a902
(B 1 12 a1080
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a1081
(B 8 1 a1082
(B 8 3 a1083
(B 8 4 a417
(B 8 5 a1084
(B 8 6 T22
(B 8 7 a1103
(B 8 10 a1104
(B 8 11 a1105
(B 8 12 a1106
(B 8 13 a1107
(X 8))))))))))))
(B 6 10 a542
(B 6 11 a962
(B 6 12 a836
(B 6 13 a1108
(X 6))))))))))))

def T24 : Tr :=
(B 1 0 a907
(B 1 3 a908
(B 1 4 a405
(B 1 5 a1078
(B 1 6 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a1120
(B 7 3 a372
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a1060
(B 2 6 a1042
(B 2 7 a914
(B 2 8 a915
(B 2 9 a1117
(B 2 10 a916
(B 2 11 a917
(B 2 12 a1065
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a1088
(B 7 8 a1089
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1090
(B 7 12 a1121
(B 7 13 a388
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1120
(B 7 3 a1122
(B 7 4 a864
(B 7 5 a1117
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1123
(B 7 12 a1124
(B 7 13 a388
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a935
(B 5 8 a936
(B 5 9 a1098
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 1 7 a954
(B 1 9 (B 12 0 a909
(B 12 1 a910
(B 12 2 a911
(B 12 3 (B 7 0 a1120
(B 7 3 a372
(B 7 4 a842
(B 7 5 (B 2 0 a912
(B 2 1 a913
(B 2 4 a1060
(B 2 6 a1042
(B 2 7 a914
(B 2 8 a915
(B 2 9 a1117
(B 2 10 a916
(B 2 11 a917
(B 2 12 a1065
(B 2 13 a918
(X 2))))))))))))
(B 7 6 a1088
(B 7 8 a1089
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1090
(B 7 12 a1121
(B 7 13 a388
(X 7))))))))))))
(B 12 5 a923
(B 12 7 a924
(B 12 8 a925
(B 12 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 a926
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1120
(B 7 3 a1122
(B 7 4 a864
(B 7 5 a1117
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a376
(B 7 10 a377
(B 7 11 a1123
(B 7 12 a1124
(B 7 13 a388
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a932
(B 5 1 a933
(B 5 2 a934
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a935
(B 5 8 a936
(B 5 9 a1098
(B 5 10 a938
(B 5 11 a939
(B 5 13 a940
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 12 10 a941
(B 12 11 a942
(B 12 13 a943
(X 12))))))))))))
(B 1 10 a955
(B 1 11 a956
(B 1 12 a1080
(B 1 13 a957
(X 1))))))))))))

def T25 : Tr :=
(B 6 1 (B 7 0 a1050
(B 7 3 a372
(B 7 4 (B 12 0 a1051
(B 12 1 a840
(B 12 2 a1052
(B 12 3 a842
(B 12 5 a1053
(B 12 7 a1054
(B 12 8 a844
(B 12 9 a864
(B 12 10 a1055
(B 12 11 a1056
(B 12 13 a1057
(X 12))))))))))))
(B 7 5 (B 2 0 a1058
(B 2 1 a1059
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a1061
(B 2 8 a1062
(B 2 9 a1117
(B 2 10 a1064
(B 2 11 a1046
(B 2 12 a1065
(B 2 13 a1066
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a375
(B 7 9 a376
(B 7 10 a377
(B 7 11 a378
(B 7 12 (B 5 0 a1067
(B 5 1 a1068
(B 5 2 a1069
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1072
(B 5 8 a1073
(B 5 9 a1118
(B 5 10 a1075
(B 5 11 a1076
(B 5 13 a1077
(X 5))))))))))))
(B 7 13 a383
(X 7))))))))))))
(B 6 2 a541
(B 6 3 a1119
(B 6 4 a805
(B 6 5 a806
(B 6 8 (B 1 0 a870
(B 1 3 a871
(B 1 4 a405
(B 1 5 a1078
(B 1 6 (B 7 0 a1079
(B 7 3 a372
(B 7 4 (B 12 0 a872
(B 12 1 a873
(B 12 2 a874
(B 12 3 a842
(B 12 5 a875
(B 12 7 a876
(B 12 8 a844
(B 12 9 a864
(B 12 10 a877
(B 12 11 a878
(B 12 13 a879
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a882
(B 2 8 a1062
(B 2 9 a1117
(B 2 10 a883
(B 2 11 a884
(B 2 12 a1065
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a375
(B 7 9 a376
(B 7 10 a377
(B 7 11 a378
(B 7 12 (B 5 0 a886
(B 5 1 a887
(B 5 2 a888
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a889
(B 5 8 a1073
(B 5 9 a1118
(B 5 10 a890
(B 5 11 a891
(B 5 13 a892
(X 5))))))))))))
(B 7 13 a387
(X 7))))))))))))
(B 1 7 a899
(B 1 9 a900
(B 1 10 a901
(B 1 11 a902
(B 1 12 a1080
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a904
(B 8 1 a905
(B 8 3 a906
(B 8 4 a417
(B 8 5 a1084
(B 8 6 T24
(B 8 7 a958
(B 8 10 a959
(B 8 11 a960
(B 8 12 a1106
(B 8 13 a961
(X 8))))))))))))
(B 6 10 a542
(B 6 11 a1125
(B 6 12 a836
(B 6 13 a1108
(X 6))))))))))))

def T26 : Tr :=
(B 9 0 a395
(B 9 1 a396
(B 9 2 (B 13 0 a397
(B 13 2 a398
(B 13 3 a1049
(B 13 4 a400
(B 13 5 a401
(B 13 6 T23
(B 13 8 (B 1 0 a1109
(B 1 3 a404
(B 1 4 a405
(B 1 5 a1078
(B 1 6 a407
(B 1 7 a1110
(B 1 9 a409
(B 1 10 a410
(B 1 11 a411
(B 1 12 a1080
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a1111
(B 8 1 a1112
(B 8 3 a416
(B 8 4 a417
(B 8 5 a1084
(B 8 6 a419
(B 8 7 a1113
(B 8 10 a421
(B 8 11 a422
(B 8 12 a1106
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a425
(B 13 11 a426
(B 13 12 a427
(X 13))))))))))))
(B 9 4 a428
(B 9 5 a429
(B 9 6 (B 6 1 a1114
(B 6 2 a541
(B 6 3 a869
(B 6 4 a805
(B 6 5 a806
(B 6 8 a895
(B 6 9 a946
(B 6 10 a542
(B 6 11 a962
(B 6 12 a836
(B 6 13 a1115
(X 6))))))))))))
(B 9 7 (B 13 0 a397
(B 13 2 a398
(B 13 3 a1116
(B 13 4 a400
(B 13 5 a401
(B 13 6 T25
(B 13 8 (B 1 0 a1109
(B 1 3 a404
(B 1 4 a405
(B 1 5 a1078
(B 1 6 a407
(B 1 7 a1110
(B 1 9 a409
(B 1 10 a410
(B 1 11 a411
(B 1 12 a1080
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a1126
(B 8 1 a1127
(B 8 3 a434
(B 8 4 a417
(B 8 5 a1084
(B 8 6 a436
(B 8 7 a1128
(B 8 10 a1129
(B 8 11 a439
(B 8 12 a1106
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a425
(B 13 11 a426
(B 13 12 a427
(X 13))))))))))))
(B 9 8 a441
(B 9 11 a442
(B 9 12 a443
(B 9 13 a444
(X 9))))))))))))

def T27 : Tr :=
(B 4 1 (B 13 0 a548
(B 13 2 a549
(B 13 3 a550
(B 13 4 T19
(B 13 5 a973
(B 13 6 a974
(B 13 8 a975
(B 13 9 a976
(B 13 10 a977
(B 13 11 a978
(B 13 12 a979
(X 13))))))))))))
(B 4 2 a260
(B 4 3 (B 7 0 a263
(B 7 3 a532
(B 7 4 a980
(B 7 5 T20
(B 7 6 a286
(B 7 8 a533
(B 7 9 a534
(B 7 10 a535
(B 7 11 a290
(B 7 12 a1010
(B 7 13 a292
(X 7))))))))))))
(B 4 5 a301
(B 4 7 a302
(B 4 8 (B 1 0 a303
(B 1 3 a304
(B 1 4 (B 7 0 a305
(B 7 3 a306
(B 7 4 a1011
(B 7 5 (B 2 0 a1012
(B 2 1 a1013
(B 2 4 a1014
(B 2 6 a1015
(B 2 7 a1016
(B 2 8 a1017
(B 2 9 a1018
(B 2 10 a1019
(B 2 11 a1020
(B 2 12 a1021
(B 2 13 a1022
(X 2))))))))))))
(B 7 6 a308
(B 7 8 a536
(B 7 9 a320
(B 7 10 a321
(B 7 11 a322
(B 7 12 a1023
(B 7 13 a324
(X 7))))))))))))
(B 1 5 a1024
(B 1 6 a326
(B 1 7 a327
(B 1 9 a328
(B 1 10 a329
(B 1 11 a330
(B 1 12 a1025
(B 1 13 a332
(X 1))))))))))))
(B 4 9 (B 7 0 a336
(B 7 3 a337
(B 7 4 a1026
(B 7 5 (B 2 0 a1027
(B 2 1 a1028
(B 2 4 a1029
(B 2 6 a1030
(B 2 7 a1031
(B 2 8 a1032
(B 2 9 a1033
(B 2 10 a1034
(B 2 11 a1035
(B 2 12 a1036
(B 2 13 a1037
(X 2))))))))))))
(B 7 6 a339
(B 7 8 a537
(B 7 9 a538
(B 7 10 a539
(B 7 11 a354
(B 7 12 a1038
(B 7 13 a356
(X 7))))))))))))
(B 4 10 a369
(B 4 11 a370
(B 4 12 a247
(B 4 13 (B 0 1 a1039
(B 0 2 a540
(B 0 3 a1040
(B 0 4 (B 10 0 a309
(B 10 1 a391
(B 10 4 a392
(B 10 5 a393
(B 10 6 T21
(B 10 7 T26
(B 10 8 a445
(B 10 9 a446
(B 10 11 a447
(B 10 12 a448
(B 10 13 a449
(X 10))))))))))))
(B 0 5 a1130
(B 0 6 a451
(B 0 8 a1131
(B 0 9 a1132
(B 0 10 a543
(B 0 11 a1133
(B 0 12 a1134
(X 0))))))))))))
(X 4))))))))))))

def T28 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 7 0 a627
(B 7 3 a1165
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a1166
(B 12 8 a634
(B 12 9 a635
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a610
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a1167
(B 7 9 a1168
(B 7 10 a1169
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a1170
(B 5 8 a655
(B 5 9 a656
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 4 a661
(B 9 5 a1171
(B 9 6 a1172
(B 9 7 (B 7 0 a627
(B 7 3 a1165
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a1166
(B 12 8 a634
(B 12 9 a664
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a610
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a1167
(B 7 9 a1168
(B 7 10 a1169
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a1170
(B 5 8 a655
(B 5 9 a666
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 8 a667
(B 9 11 a1173
(B 9 12 a669
(B 9 13 a670
(X 9))))))))))))

def T29 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 7 0 a676
(B 7 3 a1176
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a1177
(B 12 8 a634
(B 12 9 a635
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a678
(B 2 8 a644
(B 2 9 a645
(B 2 10 a646
(B 2 11 a679
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a458
(B 7 9 a1178
(B 7 10 a1179
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a1180
(B 5 8 a655
(B 5 9 a656
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 4 a1181
(B 9 5 a1182
(B 9 6 a1183
(B 9 7 (B 7 0 a676
(B 7 3 a1176
(B 7 4 (B 12 0 a628
(B 12 1 a629
(B 12 2 a630
(B 12 3 a631
(B 12 5 a632
(B 12 7 a1177
(B 12 8 a634
(B 12 9 a664
(B 12 10 a636
(B 12 11 a637
(B 12 13 a638
(X 12))))))))))))
(B 7 5 (B 2 0 a639
(B 2 1 a640
(B 2 4 a641
(B 2 6 a642
(B 2 7 a678
(B 2 8 a644
(B 2 9 a665
(B 2 10 a646
(B 2 11 a679
(B 2 12 a647
(B 2 13 a648
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a458
(B 7 9 a1178
(B 7 10 a1179
(B 7 11 a257
(B 7 12 (B 5 0 a649
(B 5 1 a650
(B 5 2 a651
(B 5 3 a652
(B 5 4 a653
(B 5 7 a1180
(B 5 8 a655
(B 5 9 a666
(B 5 10 a657
(B 5 11 a658
(B 5 13 a659
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 8 a1184
(B 9 11 a1185
(B 9 12 a1186
(B 9 13 a1187
(X 9))))))))))))

def T30 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 2 0 a716
(B 2 1 a717
(B 2 4 (B 12 0 a1193
(B 12 1 a1194
(B 12 2 a1195
(B 12 3 a562
(B 12 5 a1196
(B 12 7 a1197
(B 12 8 a1198
(B 12 9 a718
(B 12 10 a1199
(B 12 11 a604
(B 12 13 a1200
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a703
(B 7 3 a1201
(B 7 4 a1202
(B 7 5 a645
(B 7 6 a1203
(B 7 8 a1204
(B 7 9 a459
(B 7 10 a1205
(B 7 11 a1206
(B 7 12 a726
(B 7 13 a1207
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a1208
(B 5 1 a1209
(B 5 2 a1210
(B 5 3 a572
(B 5 4 a573
(B 5 7 a1211
(B 5 8 a1212
(B 5 9 a734
(B 5 10 a1213
(B 5 11 a619
(B 5 13 a1214
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 9 4 a1215
(B 9 5 a1216
(B 9 6 a1217
(B 9 7 (B 2 0 a716
(B 2 1 a717
(B 2 4 (B 12 0 a1193
(B 12 1 a1194
(B 12 2 a1195
(B 12 3 a562
(B 12 5 a1196
(B 12 7 a1197
(B 12 8 a1198
(B 12 9 a718
(B 12 10 a1199
(B 12 11 a604
(B 12 13 a1200
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a745
(B 7 3 a1218
(B 7 4 a1219
(B 7 5 a665
(B 7 6 a1220
(B 7 8 a1221
(B 7 9 a459
(B 7 10 a460
(B 7 11 a1222
(B 7 12 a753
(B 7 13 a1223
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a1208
(B 5 1 a1209
(B 5 2 a1210
(B 5 3 a572
(B 5 4 a573
(B 5 7 a1211
(B 5 8 a1212
(B 5 9 a734
(B 5 10 a1213
(B 5 11 a619
(B 5 13 a1214
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 9 8 a1224
(B 9 11 a1225
(B 9 12 a1226
(B 9 13 a1227
(X 9))))))))))))

def T31 : Tr :=
(B 9 0 a625
(B 9 1 a626
(B 9 2 (B 2 0 a716
(B 2 1 a717
(B 2 4 (B 12 0 a1193
(B 12 1 a1194
(B 12 2 a1195
(B 12 3 a562
(B 12 5 a1196
(B 12 7 a1197
(B 12 8 a1198
(B 12 9 a718
(B 12 10 a1199
(B 12 11 a604
(B 12 13 a1200
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a703
(B 7 3 a1201
(B 7 4 a1202
(B 7 5 a645
(B 7 6 a1203
(B 7 8 a1204
(B 7 9 a459
(B 7 10 a1205
(B 7 11 a1206
(B 7 12 a726
(B 7 13 a1207
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a1208
(B 5 1 a1209
(B 5 2 a1210
(B 5 3 a572
(B 5 4 a573
(B 5 7 a1211
(B 5 8 a1212
(B 5 9 a734
(B 5 10 a1213
(B 5 11 a619
(B 5 13 a1214
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 9 4 a1215
(B 9 5 a1216
(B 9 6 a1217
(B 9 7 (B 2 0 a716
(B 2 1 a717
(B 2 4 (B 12 0 a1193
(B 12 1 a1194
(B 12 2 a1195
(B 12 3 a562
(B 12 5 a1196
(B 12 7 a1197
(B 12 8 a1198
(B 12 9 a718
(B 12 10 a1199
(B 12 11 a604
(B 12 13 a1200
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a704
(B 2 8 a720
(B 2 9 (B 7 0 a745
(B 7 3 a1218
(B 7 4 a1219
(B 7 5 a665
(B 7 6 a1220
(B 7 8 a1221
(B 7 9 a459
(B 7 10 a460
(B 7 11 a1222
(B 7 12 a753
(B 7 13 a1223
(X 7))))))))))))
(B 2 10 a728
(B 2 11 a705
(B 2 12 (B 5 0 a1208
(B 5 1 a1209
(B 5 2 a1210
(B 5 3 a572
(B 5 4 a573
(B 5 7 a1211
(B 5 8 a1212
(B 5 9 a734
(B 5 10 a1213
(B 5 11 a619
(B 5 13 a1214
(X 5))))))))))))
(B 2 13 a738
(X 2))))))))))))
(B 9 8 a1224
(B 9 11 a1225
(B 9 12 a1226
(B 9 13 a1227
(X 9))))))))))))

def T32 : Tr :=
(B 10 0 a551
(B 10 1 a552
(B 10 4 a553
(B 10 5 a1137
(B 10 6 (B 6 1 a1138
(B 6 2 a1139
(B 6 3 (B 2 0 a560
(B 2 1 a561
(B 2 4 (B 12 0 a1140
(B 12 1 a1141
(B 12 2 a1142
(B 12 3 a562
(B 12 5 a1143
(B 12 7 a1144
(B 12 8 a1145
(B 12 9 a1146
(B 12 10 a1147
(B 12 11 a604
(B 12 13 a1148
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a564
(B 2 8 a565
(B 2 9 a566
(B 2 10 a567
(B 2 11 a568
(B 2 12 (B 5 0 a1149
(B 5 1 a1150
(B 5 2 a1151
(B 5 3 a572
(B 5 4 a573
(B 5 7 a1152
(B 5 8 a1153
(B 5 9 a1154
(B 5 10 a1155
(B 5 11 a619
(B 5 13 a1156
(X 5))))))))))))
(B 2 13 a580
(X 2))))))))))))
(B 6 4 a1157
(B 6 5 a1158
(B 6 8 a1159
(B 6 9 a1160
(B 6 10 a1161
(B 6 11 a1162
(B 6 12 a1163
(B 6 13 a1164
(X 6))))))))))))
(B 10 7 (B 6 1 T28
(B 6 2 a1139
(B 6 3 a671
(B 6 4 a1157
(B 6 5 a1158
(B 6 8 (B 1 0 a672
(B 1 3 a1174
(B 1 4 a674
(B 1 5 a1175
(B 1 6 T29
(B 1 7 a688
(B 1 9 a1188
(B 1 10 a1189
(B 1 11 a691
(B 1 12 a692
(B 1 13 a693
(X 1))))))))))))
(B 6 9 (B 8 0 a694
(B 8 1 a695
(B 8 3 a1190
(B 8 4 a697
(B 8 5 a1191
(B 8 6 (B 1 0 a672
(B 1 3 a1192
(B 1 4 a674
(B 1 5 a1175
(B 1 6 T30
(B 1 7 a758
(B 1 9 T31
(B 1 10 a759
(B 1 11 a760
(B 1 12 a692
(B 1 13 a693
(X 1))))))))))))
(B 8 7 a761
(B 8 10 a762
(B 8 11 a763
(B 8 12 a764
(B 8 13 a765
(X 8))))))))))))
(B 6 10 a1228
(B 6 11 a1162
(B 6 12 a1163
(B 6 13 a1164
(X 6))))))))))))
(B 10 8 a768
(B 10 9 a769
(B 10 11 a1229
(B 10 12 a771
(B 10 13 a772
(X 10))))))))))))

def T33 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 7 0 a627
(B 7 3 a1165
(B 7 4 (B 12 0 a1253
(B 12 1 a840
(B 12 2 a1254
(B 12 3 a842
(B 12 5 a1255
(B 12 7 a1166
(B 12 8 a844
(B 12 9 a845
(B 12 10 a1256
(B 12 11 a1257
(B 12 13 a1258
(X 12))))))))))))
(B 7 5 (B 2 0 a849
(B 2 1 a850
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a851
(B 2 9 a852
(B 2 10 a853
(B 2 11 a610
(B 2 12 a647
(B 2 13 a854
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a1167
(B 7 9 a1168
(B 7 10 a1169
(B 7 11 a257
(B 7 12 (B 5 0 a1259
(B 5 1 a856
(B 5 2 a1260
(B 5 3 a858
(B 5 4 a653
(B 5 7 a1170
(B 5 8 a859
(B 5 9 a860
(B 5 10 a1261
(B 5 11 a1262
(B 5 13 a1263
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 4 a661
(B 9 5 a1171
(B 9 6 a1172
(B 9 7 (B 7 0 a627
(B 7 3 a1165
(B 7 4 (B 12 0 a1253
(B 12 1 a840
(B 12 2 a1254
(B 12 3 a842
(B 12 5 a1255
(B 12 7 a1166
(B 12 8 a844
(B 12 9 a864
(B 12 10 a1256
(B 12 11 a1257
(B 12 13 a1258
(X 12))))))))))))
(B 7 5 (B 2 0 a849
(B 2 1 a850
(B 2 4 a641
(B 2 6 a642
(B 2 7 a643
(B 2 8 a851
(B 2 9 a865
(B 2 10 a853
(B 2 11 a610
(B 2 12 a647
(B 2 13 a854
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a1167
(B 7 9 a1168
(B 7 10 a1169
(B 7 11 a257
(B 7 12 (B 5 0 a1259
(B 5 1 a856
(B 5 2 a1260
(B 5 3 a858
(B 5 4 a653
(B 5 7 a1170
(B 5 8 a859
(B 5 9 a866
(B 5 10 a1261
(B 5 11 a1262
(B 5 13 a1263
(X 5))))))))))))
(B 7 13 a660
(X 7))))))))))))
(B 9 8 a867
(B 9 11 a1173
(B 9 12 a669
(B 9 13 a868
(X 9))))))))))))

def T34 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 7 0 a676
(B 7 3 a1176
(B 7 4 (B 12 0 a1265
(B 12 1 a1266
(B 12 2 a1267
(B 12 3 a842
(B 12 5 a1268
(B 12 7 a1269
(B 12 8 a844
(B 12 9 a845
(B 12 10 a1270
(B 12 11 a1257
(B 12 13 a1271
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a641
(B 2 6 a642
(B 2 7 a882
(B 2 8 a851
(B 2 9 a852
(B 2 10 a883
(B 2 11 a884
(B 2 12 a647
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a458
(B 7 9 a1178
(B 7 10 a1179
(B 7 11 a257
(B 7 12 (B 5 0 a1272
(B 5 1 a1273
(B 5 2 a1274
(B 5 3 a858
(B 5 4 a653
(B 5 7 a1275
(B 5 8 a859
(B 5 9 a860
(B 5 10 a1276
(B 5 11 a1262
(B 5 13 a1277
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 4 a1278
(B 9 5 a1279
(B 9 6 a1280
(B 9 7 (B 7 0 a676
(B 7 3 a1176
(B 7 4 (B 12 0 a1265
(B 12 1 a1266
(B 12 2 a1267
(B 12 3 a842
(B 12 5 a1268
(B 12 7 a1269
(B 12 8 a844
(B 12 9 a864
(B 12 10 a1270
(B 12 11 a1257
(B 12 13 a1271
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a641
(B 2 6 a642
(B 2 7 a882
(B 2 8 a851
(B 2 9 a865
(B 2 10 a883
(B 2 11 a884
(B 2 12 a647
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a253
(B 7 8 a458
(B 7 9 a1178
(B 7 10 a1179
(B 7 11 a257
(B 7 12 (B 5 0 a1272
(B 5 1 a1273
(B 5 2 a1274
(B 5 3 a858
(B 5 4 a653
(B 5 7 a1275
(B 5 8 a859
(B 5 9 a866
(B 5 10 a1276
(B 5 11 a1262
(B 5 13 a1277
(X 5))))))))))))
(B 7 13 a681
(X 7))))))))))))
(B 9 8 a1281
(B 9 11 a1282
(B 9 12 a1283
(B 9 13 a1284
(X 9))))))))))))

def T35 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a703
(B 7 3 a927
(B 7 4 a1297
(B 7 5 a852
(B 7 6 a253
(B 7 8 a928
(B 7 9 a459
(B 7 10 a929
(B 7 11 a930
(B 7 12 a931
(B 7 13 a922
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a790
(B 5 4 a573
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a937
(B 5 10 a1303
(B 5 11 a832
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 9 4 a1305
(B 9 5 a1306
(B 9 6 a1307
(B 9 7 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a745
(B 7 3 a948
(B 7 4 a1308
(B 7 5 a865
(B 7 6 a253
(B 7 8 a928
(B 7 9 a459
(B 7 10 a460
(B 7 11 a949
(B 7 12 a950
(B 7 13 a947
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a790
(B 5 4 a573
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a937
(B 5 10 a1303
(B 5 11 a832
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 9 8 a1309
(B 9 11 a1310
(B 9 12 a1311
(B 9 13 a1312
(X 9))))))))))))

def T36 : Tr :=
(B 9 0 a395
(B 9 1 a838
(B 9 2 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a703
(B 7 3 a927
(B 7 4 a1297
(B 7 5 a852
(B 7 6 a253
(B 7 8 a928
(B 7 9 a459
(B 7 10 a929
(B 7 11 a930
(B 7 12 a931
(B 7 13 a922
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a790
(B 5 4 a573
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a937
(B 5 10 a1303
(B 5 11 a832
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 9 4 a1305
(B 9 5 a1306
(B 9 6 a1307
(B 9 7 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a745
(B 7 3 a948
(B 7 4 a1308
(B 7 5 a865
(B 7 6 a253
(B 7 8 a928
(B 7 9 a459
(B 7 10 a460
(B 7 11 a949
(B 7 12 a950
(B 7 13 a947
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a790
(B 5 4 a573
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a937
(B 5 10 a1303
(B 5 11 a832
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 9 8 a1309
(B 9 11 a1310
(B 9 12 a1311
(B 9 13 a1312
(X 9))))))))))))

def T37 : Tr :=
(B 10 0 a309
(B 10 1 a775
(B 10 4 a553
(B 10 5 a1137
(B 10 6 (B 6 1 a1138
(B 6 2 a484
(B 6 3 (B 2 0 a779
(B 2 1 a780
(B 2 4 (B 12 0 a1232
(B 12 1 a1233
(B 12 2 a1234
(B 12 3 a24
(B 12 5 a1235
(B 12 7 a1236
(B 12 8 a1237
(B 12 9 a1238
(B 12 10 a1239
(B 12 11 a40
(B 12 13 a1240
(X 12))))))))))))
(B 2 6 a642
(B 2 7 a782
(B 2 8 a783
(B 2 9 a784
(B 2 10 a785
(B 2 11 a786
(B 2 12 (B 5 0 a1241
(B 5 1 a1242
(B 5 2 a1243
(B 5 3 a790
(B 5 4 a573
(B 5 7 a1244
(B 5 8 a1245
(B 5 9 a1246
(B 5 10 a1247
(B 5 11 a832
(B 5 13 a1248
(X 5))))))))))))
(B 2 13 a797
(X 2))))))))))))
(B 6 4 a485
(B 6 5 a486
(B 6 8 a1249
(B 6 9 a1250
(B 6 10 a1251
(B 6 11 a488
(B 6 12 a489
(B 6 13 a1252
(X 6))))))))))))
(B 10 7 (B 6 1 T33
(B 6 2 a484
(B 6 3 a869
(B 6 4 a485
(B 6 5 a486
(B 6 8 (B 1 0 a870
(B 1 3 a1264
(B 1 4 a674
(B 1 5 a1175
(B 1 6 T34
(B 1 7 a899
(B 1 9 a1285
(B 1 10 a1286
(B 1 11 a902
(B 1 12 a692
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a904
(B 8 1 a905
(B 8 3 a1287
(B 8 4 a697
(B 8 5 a1191
(B 8 6 (B 1 0 a907
(B 1 3 a1288
(B 1 4 a674
(B 1 5 a1175
(B 1 6 T35
(B 1 7 a954
(B 1 9 T36
(B 1 10 a955
(B 1 11 a956
(B 1 12 a692
(B 1 13 a957
(X 1))))))))))))
(B 8 7 a958
(B 8 10 a959
(B 8 11 a960
(B 8 12 a764
(B 8 13 a961
(X 8))))))))))))
(B 6 10 a487
(B 6 11 a488
(B 6 12 a489
(B 6 13 a1252
(X 6))))))))))))
(B 10 8 a963
(B 10 9 a964
(B 10 11 a1229
(B 10 12 a771
(B 10 13 a965
(X 10))))))))))))

def T38 : Tr :=
(B 1 0 a1085
(B 1 3 a1392
(B 1 4 a405
(B 1 5 a1386
(B 1 6 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1087
(B 7 3 a1093
(B 7 4 a1297
(B 7 5 a1063
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a482
(B 7 10 a1095
(B 7 11 a1096
(B 7 12 a1097
(B 7 13 a1092
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a1098
(B 5 10 a1303
(B 5 11 a1047
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 1 7 a1099
(B 1 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1087
(B 7 3 a1093
(B 7 4 a1297
(B 7 5 a1063
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a482
(B 7 10 a1095
(B 7 11 a1096
(B 7 12 a1097
(B 7 13 a1092
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a1098
(B 5 10 a1303
(B 5 11 a1047
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 1 10 a1393
(B 1 11 a1101
(B 1 12 a1080
(B 1 13 a1102
(X 1))))))))))))

def T39 : Tr :=
(B 6 1 (B 7 0 a1050
(B 7 3 a1370
(B 7 4 (B 12 0 a1371
(B 12 1 a840
(B 12 2 a1372
(B 12 3 a842
(B 12 5 a1373
(B 12 7 a1374
(B 12 8 a844
(B 12 9 a845
(B 12 10 a1375
(B 12 11 a1257
(B 12 13 a1376
(X 12))))))))))))
(B 7 5 (B 2 0 a1058
(B 2 1 a1059
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a1061
(B 2 8 a1062
(B 2 9 a1063
(B 2 10 a1064
(B 2 11 a1046
(B 2 12 a1065
(B 2 13 a1066
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a1377
(B 7 9 a1378
(B 7 10 a1379
(B 7 11 a378
(B 7 12 (B 5 0 a1380
(B 5 1 a1068
(B 5 2 a1381
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1382
(B 5 8 a1073
(B 5 9 a1074
(B 5 10 a1383
(B 5 11 a1384
(B 5 13 a1385
(X 5))))))))))))
(B 7 13 a383
(X 7))))))))))))
(B 6 2 a484
(B 6 3 a869
(B 6 4 a485
(B 6 5 a486
(B 6 8 (B 1 0 a870
(B 1 3 a1264
(B 1 4 a405
(B 1 5 a1386
(B 1 6 (B 7 0 a1079
(B 7 3 a1387
(B 7 4 (B 12 0 a1265
(B 12 1 a1266
(B 12 2 a1267
(B 12 3 a842
(B 12 5 a1268
(B 12 7 a1269
(B 12 8 a844
(B 12 9 a845
(B 12 10 a1270
(B 12 11 a1257
(B 12 13 a1271
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a882
(B 2 8 a1062
(B 2 9 a1063
(B 2 10 a883
(B 2 11 a884
(B 2 12 a1065
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a481
(B 7 9 a1388
(B 7 10 a1389
(B 7 11 a378
(B 7 12 (B 5 0 a1272
(B 5 1 a1273
(B 5 2 a1274
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1275
(B 5 8 a1073
(B 5 9 a1074
(B 5 10 a1276
(B 5 11 a1384
(B 5 13 a1277
(X 5))))))))))))
(B 7 13 a387
(X 7))))))))))))
(B 1 7 a899
(B 1 9 a1285
(B 1 10 a1286
(B 1 11 a902
(B 1 12 a1080
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a1081
(B 8 1 a1082
(B 8 3 a1390
(B 8 4 a417
(B 8 5 a1391
(B 8 6 T38
(B 8 7 a1103
(B 8 10 a1394
(B 8 11 a1105
(B 8 12 a1106
(B 8 13 a1107
(X 8))))))))))))
(B 6 10 a487
(B 6 11 a488
(B 6 12 a489
(B 6 13 a494
(X 6))))))))))))

def T40 : Tr :=
(B 1 0 a907
(B 1 3 a1288
(B 1 4 a405
(B 1 5 a1386
(B 1 6 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1120
(B 7 3 a1122
(B 7 4 a1308
(B 7 5 a1117
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a482
(B 7 10 a483
(B 7 11 a1123
(B 7 12 a1124
(B 7 13 a388
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a1098
(B 5 10 a1303
(B 5 11 a1047
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 1 7 a954
(B 1 9 (B 2 0 a912
(B 2 1 a913
(B 2 4 (B 12 0 a1289
(B 12 1 a1290
(B 12 2 a1291
(B 12 3 a24
(B 12 5 a1292
(B 12 7 a1293
(B 12 8 a1294
(B 12 9 a926
(B 12 10 a1295
(B 12 11 a40
(B 12 13 a1296
(X 12))))))))))))
(B 2 6 a1045
(B 2 7 a914
(B 2 8 a915
(B 2 9 (B 7 0 a1120
(B 7 3 a1122
(B 7 4 a1308
(B 7 5 a1117
(B 7 6 a374
(B 7 8 a1094
(B 7 9 a482
(B 7 10 a483
(B 7 11 a1123
(B 7 12 a1124
(B 7 13 a388
(X 7))))))))))))
(B 2 10 a916
(B 2 11 a917
(B 2 12 (B 5 0 a1298
(B 5 1 a1299
(B 5 2 a1300
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a1301
(B 5 8 a1302
(B 5 9 a1098
(B 5 10 a1303
(B 5 11 a1047
(B 5 13 a1304
(X 5))))))))))))
(B 2 13 a918
(X 2))))))))))))
(B 1 10 a955
(B 1 11 a956
(B 1 12 a1080
(B 1 13 a957
(X 1))))))))))))

def T41 : Tr :=
(B 6 1 (B 7 0 a1050
(B 7 3 a1370
(B 7 4 (B 12 0 a1371
(B 12 1 a840
(B 12 2 a1372
(B 12 3 a842
(B 12 5 a1373
(B 12 7 a1374
(B 12 8 a844
(B 12 9 a864
(B 12 10 a1375
(B 12 11 a1257
(B 12 13 a1376
(X 12))))))))))))
(B 7 5 (B 2 0 a1058
(B 2 1 a1059
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a1061
(B 2 8 a1062
(B 2 9 a1117
(B 2 10 a1064
(B 2 11 a1046
(B 2 12 a1065
(B 2 13 a1066
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a1377
(B 7 9 a1378
(B 7 10 a1379
(B 7 11 a378
(B 7 12 (B 5 0 a1380
(B 5 1 a1068
(B 5 2 a1381
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1382
(B 5 8 a1073
(B 5 9 a1118
(B 5 10 a1383
(B 5 11 a1384
(B 5 13 a1385
(X 5))))))))))))
(B 7 13 a383
(X 7))))))))))))
(B 6 2 a484
(B 6 3 a1119
(B 6 4 a485
(B 6 5 a486
(B 6 8 (B 1 0 a870
(B 1 3 a1264
(B 1 4 a405
(B 1 5 a1386
(B 1 6 (B 7 0 a1079
(B 7 3 a1387
(B 7 4 (B 12 0 a1265
(B 12 1 a1266
(B 12 2 a1267
(B 12 3 a842
(B 12 5 a1268
(B 12 7 a1269
(B 12 8 a844
(B 12 9 a864
(B 12 10 a1270
(B 12 11 a1257
(B 12 13 a1271
(X 12))))))))))))
(B 7 5 (B 2 0 a880
(B 2 1 a881
(B 2 4 a1060
(B 2 6 a1045
(B 2 7 a882
(B 2 8 a1062
(B 2 9 a1117
(B 2 10 a883
(B 2 11 a884
(B 2 12 a1065
(B 2 13 a885
(X 2))))))))))))
(B 7 6 a374
(B 7 8 a481
(B 7 9 a1388
(B 7 10 a1389
(B 7 11 a378
(B 7 12 (B 5 0 a1272
(B 5 1 a1273
(B 5 2 a1274
(B 5 3 a1070
(B 5 4 a1071
(B 5 7 a1275
(B 5 8 a1073
(B 5 9 a1118
(B 5 10 a1276
(B 5 11 a1384
(B 5 13 a1277
(X 5))))))))))))
(B 7 13 a387
(X 7))))))))))))
(B 1 7 a899
(B 1 9 a1285
(B 1 10 a1286
(B 1 11 a902
(B 1 12 a1080
(B 1 13 a903
(X 1))))))))))))
(B 6 9 (B 8 0 a904
(B 8 1 a905
(B 8 3 a1287
(B 8 4 a417
(B 8 5 a1391
(B 8 6 T40
(B 8 7 a958
(B 8 10 a959
(B 8 11 a960
(B 8 12 a1106
(B 8 13 a961
(X 8))))))))))))
(B 6 10 a487
(B 6 11 a488
(B 6 12 a489
(B 6 13 a494
(X 6))))))))))))

def T42 : Tr :=
(B 9 0 a395
(B 9 1 a396
(B 9 2 (B 13 0 a397
(B 13 2 a1368
(B 13 3 a1049
(B 13 4 a400
(B 13 5 a1369
(B 13 6 T39
(B 13 8 (B 1 0 a1109
(B 1 3 a1395
(B 1 4 a405
(B 1 5 a1386
(B 1 6 a407
(B 1 7 a1110
(B 1 9 a1396
(B 1 10 a1397
(B 1 11 a411
(B 1 12 a1080
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a1111
(B 8 1 a1112
(B 8 3 a1398
(B 8 4 a417
(B 8 5 a1391
(B 8 6 a419
(B 8 7 a1113
(B 8 10 a1399
(B 8 11 a422
(B 8 12 a1106
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a1400
(B 13 11 a1401
(B 13 12 a427
(X 13))))))))))))
(B 9 4 a428
(B 9 5 a1402
(B 9 6 (B 6 1 a1403
(B 6 2 a484
(B 6 3 a869
(B 6 4 a485
(B 6 5 a486
(B 6 8 a1280
(B 6 9 a1307
(B 6 10 a487
(B 6 11 a488
(B 6 12 a489
(B 6 13 a503
(X 6))))))))))))
(B 9 7 (B 13 0 a397
(B 13 2 a1368
(B 13 3 a1116
(B 13 4 a400
(B 13 5 a1369
(B 13 6 T41
(B 13 8 (B 1 0 a1109
(B 1 3 a1395
(B 1 4 a405
(B 1 5 a1386
(B 1 6 a407
(B 1 7 a1110
(B 1 9 a1396
(B 1 10 a1397
(B 1 11 a411
(B 1 12 a1080
(B 1 13 a413
(X 1))))))))))))
(B 13 9 (B 8 0 a1126
(B 8 1 a1127
(B 8 3 a1404
(B 8 4 a417
(B 8 5 a1391
(B 8 6 a436
(B 8 7 a1128
(B 8 10 a1129
(B 8 11 a439
(B 8 12 a1106
(B 8 13 a424
(X 8))))))))))))
(B 13 10 a1400
(B 13 11 a1401
(B 13 12 a427
(X 13))))))))))))
(B 9 8 a441
(B 9 11 a1405
(B 9 12 a443
(B 9 13 a444
(X 9))))))))))))

def T43 : Tr :=
(B 4 1 (B 13 0 a548
(B 13 2 a1135
(B 13 3 a1136
(B 13 4 (B 0 1 T32
(B 0 2 a1230
(B 0 3 a1231
(B 0 4 T37
(B 0 5 a1313
(B 0 6 a967
(B 0 8 a1314
(B 0 9 a1315
(B 0 10 a1316
(B 0 11 a1317
(B 0 12 a1318
(X 0))))))))))))
(B 13 5 a1319
(B 13 6 a974
(B 13 8 a1320
(B 13 9 a1321
(B 13 10 a1322
(B 13 11 a1323
(B 13 12 a1324
(X 13))))))))))))
(B 4 2 a461
(B 4 3 (B 7 0 a263
(B 7 3 a462
(B 7 4 a1325
(B 7 5 (B 10 0 a261
(B 10 1 a262
(B 10 4 (B 6 1 a1326
(B 6 2 a484
(B 6 3 (B 2 0 a1327
(B 2 1 a1328
(B 2 4 (B 12 0 a1329
(B 12 1 a1330
(B 12 2 a1331
(B 12 3 a24
(B 12 5 a1332
(B 12 7 a28
(B 12 8 a1333
(B 12 9 a1334
(B 12 10 a1335
(B 12 11 a40
(B 12 13 a1336
(X 12))))))))))))
(B 2 6 a42
(B 2 7 a1337
(B 2 8 a1338
(B 2 9 a1339
(B 2 10 a1340
(B 2 11 a996
(B 2 12 (B 5 0 a1341
(B 5 1 a1342
(B 5 2 a1343
(B 5 3 a51
(B 5 4 a52
(B 5 7 a1344
(B 5 8 a1345
(B 5 9 a1346
(B 5 10 a1347
(B 5 11 a57
(B 5 13 a1348
(X 5))))))))))))
(B 2 13 a1349
(X 2))))))))))))
(B 6 4 a485
(B 6 5 a486
(B 6 8 a1350
(B 6 9 a1351
(B 6 10 a1352
(B 6 11 a488
(B 6 12 a489
(B 6 13 a1353
(X 6))))))))))))
(B 10 5 a1354
(B 10 6 a294
(B 10 7 a295
(B 10 8 a296
(B 10 9 a297
(B 10 11 a298
(B 10 12 a1355
(B 10 13 a300
(X 10))))))))))))
(B 7 6 a286
(B 7 8 a463
(B 7 9 a464
(B 7 10 a465
(B 7 11 a290
(B 7 12 a1356
(B 7 13 a292
(X 7))))))))))))
(B 4 5 a466
(B 4 7 a77
(B 4 8 (B 1 0 a303
(B 1 3 a1357
(B 1 4 (B 7 0 a305
(B 7 3 a467
(B 7 4 a1358
(B 7 5 (B 2 0 a1012
(B 2 1 a1013
(B 2 4 a1014
(B 2 6 a1015
(B 2 7 a1016
(B 2 8 a1017
(B 2 9 a1018
(B 2 10 a1019
(B 2 11 a1020
(B 2 12 a1021
(B 2 13 a1022
(X 2))))))))))))
(B 7 6 a308
(B 7 8 a468
(B 7 9 a469
(B 7 10 a470
(B 7 11 a322
(B 7 12 a1359
(B 7 13 a324
(X 7))))))))))))
(B 1 5 a1360
(B 1 6 a326
(B 1 7 a327
(B 1 9 a1361
(B 1 10 a1362
(B 1 11 a330
(B 1 12 a1363
(B 1 13 a332
(X 1))))))))))))
(B 4 9 (B 7 0 a336
(B 7 3 a471
(B 7 4 a1364
(B 7 5 (B 2 0 a1027
(B 2 1 a1028
(B 2 4 a1029
(B 2 6 a1030
(B 2 7 a1031
(B 2 8 a1032
(B 2 9 a1033
(B 2 10 a1034
(B 2 11 a1035
(B 2 12 a1036
(B 2 13 a1037
(X 2))))))))))))
(B 7 6 a339
(B 7 8 a472
(B 7 9 a473
(B 7 10 a474
(B 7 11 a354
(B 7 12 a1365
(B 7 13 a356
(X 7))))))))))))
(B 4 10 a475
(B 4 11 a476
(B 4 12 a247
(B 4 13 (B 0 1 a477
(B 0 2 a478
(B 0 3 a479
(B 0 4 (B 10 0 a309
(B 10 1 a391
(B 10 4 a392
(B 10 5 a1366
(B 10 6 (B 6 1 a1367
(B 6 2 a484
(B 6 3 (B 2 0 a779
(B 2 1 a780
(B 2 4 (B 12 0 a1232
(B 12 1 a1233
(B 12 2 a1234
(B 12 3 a24
(B 12 5 a1235
(B 12 7 a1236
(B 12 8 a1237
(B 12 9 a1238
(B 12 10 a1239
(B 12 11 a40
(B 12 13 a1240
(X 12))))))))))))
(B 2 6 a1045
(B 2 7 a782
(B 2 8 a783
(B 2 9 a784
(B 2 10 a785
(B 2 11 a786
(B 2 12 (B 5 0 a1241
(B 5 1 a1242
(B 5 2 a1243
(B 5 3 a1043
(B 5 4 a1044
(B 5 7 a1244
(B 5 8 a1245
(B 5 9 a1246
(B 5 10 a1247
(B 5 11 a1047
(B 5 13 a1248
(X 5))))))))))))
(B 2 13 a797
(X 2))))))))))))
(B 6 4 a485
(B 6 5 a486
(B 6 8 a1249
(B 6 9 a1250
(B 6 10 a1251
(B 6 11 a488
(B 6 12 a489
(B 6 13 a491
(X 6))))))))))))
(B 10 7 T42
(B 10 8 a445
(B 10 9 a446
(B 10 11 a1406
(B 10 12 a448
(B 10 13 a449
(X 10))))))))))))
(B 0 5 a507
(B 0 6 a451
(B 0 8 a508
(B 0 9 a509
(B 0 10 a510
(B 0 11 a1407
(B 0 12 a512
(X 0))))))))))))
(X 4))))))))))))

def T44 : Tr :=
(B 11 0 a0
(B 11 1 a1
(B 11 2 (B 3 0 a2
(B 3 1 a3
(B 3 2 T2
(B 3 4 (B 4 1 a230
(B 4 2 a15
(B 4 3 a231
(B 4 5 a232
(B 4 7 a77
(B 4 8 a233
(B 4 9 a234
(B 4 10 a235
(B 4 11 (B 2 0 a236
(B 2 1 a237
(B 2 4 a238
(B 2 6 a239
(B 2 7 a240
(B 2 8 a241
(B 2 9 a242
(B 2 10 a243
(B 2 11 a244
(B 2 12 a245
(B 2 13 a246
(X 2))))))))))))
(B 4 12 a247
(B 4 13 a248
(X 4))))))))))))
(B 3 6 T4
(B 3 7 T6
(B 3 8 a513
(B 3 9 a514
(B 3 10 a515
(B 3 12 (B 4 1 a516
(B 4 2 a15
(B 4 3 a517
(B 4 5 a232
(B 4 7 a77
(B 4 8 a518
(B 4 9 a519
(B 4 10 a520
(B 4 11 (B 2 0 a236
(B 2 1 a237
(B 2 4 a238
(B 2 6 a239
(B 2 7 a240
(B 2 8 a241
(B 2 9 a242
(B 2 10 a243
(B 2 11 a244
(B 2 12 a245
(B 2 13 a246
(X 2))))))))))))
(B 4 12 a247
(B 4 13 a521
(X 4))))))))))))
(B 3 13 a522
(X 3))))))))))))
(B 11 3 a523
(B 11 4 (B 4 1 a524
(B 4 2 a15
(B 4 3 a525
(B 4 5 a526
(B 4 7 a77
(B 4 8 a527
(B 4 9 a528
(B 4 10 a529
(B 4 11 a530
(B 4 12 a247
(B 4 13 a531
(X 4))))))))))))
(B 11 7 (B 3 0 a2
(B 3 1 a3
(B 3 2 T8
(B 3 4 (B 4 1 a230
(B 4 2 a15
(B 4 3 a231
(B 4 5 a526
(B 4 7 a77
(B 4 8 a233
(B 4 9 a234
(B 4 10 a235
(B 4 11 (B 2 0 a236
(B 2 1 a237
(B 2 4 a545
(B 2 6 a239
(B 2 7 a240
(B 2 8 a241
(B 2 9 a242
(B 2 10 a243
(B 2 11 a546
(B 2 12 a547
(B 2 13 a246
(X 2))))))))))))
(B 4 12 a247
(B 4 13 a248
(X 4))))))))))))
(B 3 6 T27
(B 3 7 T43
(B 3 8 a513
(B 3 9 a514
(B 3 10 a515
(B 3 12 (B 4 1 a516
(B 4 2 a15
(B 4 3 a517
(B 4 5 a526
(B 4 7 a77
(B 4 8 a518
(B 4 9 a519
(B 4 10 a520
(B 4 11 (B 2 0 a236
(B 2 1 a237
(B 2 4 a545
(B 2 6 a239
(B 2 7 a240
(B 2 8 a241
(B 2 9 a242
(B 2 10 a243
(B 2 11 a546
(B 2 12 a547
(B 2 13 a246
(X 2))))))))))))
(B 4 12 a247
(B 4 13 a521
(X 4))))))))))))
(B 3 13 a522
(X 3))))))))))))
(B 11 8 a1408
(B 11 9 a1409
(B 11 10 a1410
(B 11 12 (B 4 1 a1411
(B 4 2 a15
(B 4 3 a1412
(B 4 5 a526
(B 4 7 a77
(B 4 8 a1413
(B 4 9 a1414
(B 4 10 a1415
(B 4 11 a1416
(B 4 12 a247
(B 4 13 a1417
(X 4))))))))))))
(B 11 13 a1418
(X 11))))))))))))

def T0 : Tr :=
T44

theorem T0_ok : chk N0 14 0 4 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30123_aux

open PEqualNP.Outside.L_lib_30123_aux in
theorem PEqualNP.Outside.L_lib_30123 : (
  let N : List (List ℕ) := [[7, 13], [2, 8], [3, 5], [5, 11], [0, 6], [6, 12], [0, 7], [1, 2], [2, 9], [3, 10], [2, 3], [5, 6], [4, 6], [1, 7]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 14 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 14 0 4 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
