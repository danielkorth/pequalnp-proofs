import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29861_aux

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

def N0 : List (List ℕ) := [[1, 10], [2, 4], [3, 9], [1, 11], [2, 5], [3, 6], [2, 7], [3, 8], [2, 3], [0, 3], [3, 12], [1, 2], [1, 13], [1, 3]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 10), (1, 2), (1, 4), (2, 3), (2, 9), (3, 1), (3, 11), (4, 2), (4, 5), (5, 3), (5, 6), (6, 2), (6, 7), (7, 3), (7, 8), (8, 2), (8, 3), (9, 0), (9, 3), (10, 3), (10, 12), (11, 1), (11, 2), (12, 1), (12, 13), (13, 1), (13, 3)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [0,1,4,5,6,7,8] 0 [11,2,3] 0
def a1 : Tr := Tr.leaf [0,1,4,5,6,7,8] 1 [11,2,3] 0
def a2 : Tr := Tr.leaf [0,1,4,5,6,7,8] 2 [11,2,3] 0
def a3 : Tr := Tr.leaf [0,1,4,5,6,7,8] 3 [11,2,3] 0
def a4 : Tr := Tr.leaf [0,1,4,5,6,7,8] 4 [11,2,3] 0
def a5 : Tr := Tr.leaf [0,1,4,5,6,7,8] 5 [11,2,3] 0
def a6 : Tr := Tr.leaf [0,1,4,5,6,7,8,9] 0 [11,2,3] 0
def a7 : Tr := Tr.leaf [0,1,4,5,6,7,8,10,12] 1 [11,2,3] 0
def a8 : Tr := Tr.leaf [0,1,4,5,6,7] 0 [11,2,3] 0
def a9 : Tr := Tr.leaf [0,1,4,5,6,7] 1 [11,2,3] 0
def a10 : Tr := Tr.leaf [0,1,4,5,6] 0 [11,2,3] 0
def a11 : Tr := Tr.leaf [0,1,4,5,6] 1 [11,2,3] 0
def a12 : Tr := Tr.leaf [0,10,12,13] 0 [11,1,2,3] 1
def a13 : Tr := Tr.leaf [0,10,12,13,2,9] 0 [11,1,4,5,3] 1
def a14 : Tr := Tr.leaf [0,1] 0 [11,2,3] 0
def a15 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,3] 1
def a16 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,5,3] 1
def a17 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,6,3] 1
def a18 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,7,3] 1
def a19 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,8,3] 1
def a20 : Tr := Tr.leaf [0,1,9] 0 [11,2,3] 0
def a21 : Tr := Tr.leaf [0,1,10,12] 1 [11,2,3] 0
def a22 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1] 0
def a23 : Tr := Tr.leaf [0,1,12] 1 [11,2,3] 0
def a24 : Tr := Tr.leaf [0,1,13] 1 [11,2,3] 0
def a25 : Tr := Tr.leaf [0,1,4] 0 [11,2,3] 0
def a26 : Tr := Tr.leaf [0,1,4] 1 [11,2,3] 0
def a27 : Tr := Tr.leaf [0,10,12,13,5,6,2,9] 0 [11,1,4,3] 1
def a28 : Tr := Tr.leaf [0,1,4,5] 0 [11,2,3] 0
def a29 : Tr := Tr.leaf [0,1,4,5] 1 [11,2,3] 0
def a30 : Tr := Tr.leaf [0,10,12,13,5,2,9] 0 [11,1,4,6,3] 1
def a31 : Tr := Tr.leaf [0,1,4,5] 2 [11,2,3] 0
def a32 : Tr := Tr.leaf [0,10,12,13,5,7,2,9] 0 [11,1,4,6,3] 1
def a33 : Tr := Tr.leaf [0,10,12,13,5,8,2,9] 0 [11,1,4,6,3] 1
def a34 : Tr := Tr.leaf [0,1,4,5,9] 0 [11,2,3] 0
def a35 : Tr := Tr.leaf [0,1,4,5,10,12] 1 [11,2,3] 0
def a36 : Tr := Tr.leaf [0,10,3] 0 [11,1,4,5,6,7,8] 0
def a37 : Tr := Tr.leaf [0,10,3,2] 2 [11,1,4,5,6,7,8] 0
def a38 : Tr := Tr.leaf [0,1] 0 [11,2,3,4] 1
def a39 : Tr := Tr.leaf [0,10,12,13,5,6,2,9] 0 [11,1,3] 1
def a40 : Tr := Tr.leaf [0,10,3,4,2] 2 [11,1,5,6,7,8] 0
def a41 : Tr := Tr.leaf [0,10,3,4,2] 2 [11,1,6,7,8] 0
def a42 : Tr := Tr.leaf [0,10,3,4,2] 2 [11,1,7,8] 0
def a43 : Tr := Tr.leaf [0,10,3,4,2] 2 [11,1,8] 0
def a44 : Tr := Tr.leaf [0,1,9] 0 [11,2,3,4] 1
def a45 : Tr := Tr.leaf [0,1,10,12] 1 [11,2,3,4] 1
def a46 : Tr := Tr.leaf [0,10,3,4,2] 2 [11,1] 0
def a47 : Tr := Tr.leaf [0,1,12] 1 [11,2,3,4] 1
def a48 : Tr := Tr.leaf [0,1,13] 1 [11,2,3,4] 1
def a49 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,4,6,7,8] 0
def a50 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4,5] 0
def a51 : Tr := Tr.leaf [0,10,3,7,2] 2 [11,1,4,5] 0
def a52 : Tr := Tr.leaf [0,10,3,8,2] 2 [11,1,4,5] 0
def a53 : Tr := Tr.leaf [0,10,3,9] 0 [11,1,4,5,6,7,8] 0
def a54 : Tr := Tr.leaf [0,10,3] 1 [11,1,4,5,6,7,8] 0
def a55 : Tr := Tr.leaf [0,10,3,12,13] 2 [11,1,4,5,6,7,8] 0
def a56 : Tr := Tr.leaf [0,10,3,13] 2 [11,1,4,5,6,7,8] 0
def a57 : Tr := Tr.leaf [0,1,4,5,12] 1 [11,2,3] 0
def a58 : Tr := Tr.leaf [0,1,4,5,13] 1 [11,2,3] 0
def a59 : Tr := Tr.leaf [0,10,12,13,5,6,2,9] 0 [11,1,4,7,3] 1
def a60 : Tr := Tr.leaf [0,10,12,13,5,6,2,9] 0 [11,1,4,8,3] 1
def a61 : Tr := Tr.leaf [0,1,4,9] 0 [11,2,3] 0
def a62 : Tr := Tr.leaf [0,1,4,10,12] 1 [11,2,3] 0
def a63 : Tr := Tr.leaf [0,10,12,13,5,6,2,9] 0 [11,1,4] 0
def a64 : Tr := Tr.leaf [0,1,4,12] 1 [11,2,3] 0
def a65 : Tr := Tr.leaf [0,1,4,13] 1 [11,2,3] 0
def a66 : Tr := Tr.leaf [0,10,12,13,6,2,9] 0 [11,1,4,5,3] 1
def a67 : Tr := Tr.leaf [0,10,12,13,7,2,9] 0 [11,1,4,5,3] 1
def a68 : Tr := Tr.leaf [0,10,12,13,8,2,9] 0 [11,1,4,5,3] 1
def a69 : Tr := Tr.leaf [0,10,12,13,9] 0 [11,1,2,3] 1
def a70 : Tr := Tr.leaf [0,10,12,13] 1 [11,1,2,3] 1
def a71 : Tr := Tr.leaf [0,10,3] 0 [11,1,2,9] 1
def a72 : Tr := Tr.leaf [0,10,3,4,5] 2 [11,1,2,9] 1
def a73 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,2,9] 1
def a74 : Tr := Tr.leaf [0,10,3,6] 2 [11,1,2,9] 1
def a75 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,2,9] 1
def a76 : Tr := Tr.leaf [0,10,3,8] 2 [11,1,2,9] 1
def a77 : Tr := Tr.leaf [0,10,3] 1 [11,1,2,9] 1
def a78 : Tr := Tr.leaf [0,10,3,12,13] 2 [11,1,2,9] 1
def a79 : Tr := Tr.leaf [0,10,3,13] 2 [11,1,2,9] 1
def a80 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9] 1
def a81 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,4] 1
def a82 : Tr := Tr.leaf [0,1,5,3] 1 [11,2,9,4] 1
def a83 : Tr := Tr.leaf [0,1,6,3] 1 [11,2,9,4] 1
def a84 : Tr := Tr.leaf [0,1,7,3] 1 [11,2,9,4] 1
def a85 : Tr := Tr.leaf [0,1,8,3] 1 [11,2,9,4] 1
def a86 : Tr := Tr.leaf [0,1,10,3] 1 [11,2,9,4] 1
def a87 : Tr := Tr.leaf [0,10,3] 0 [11,1,2,9,4] 2
def a88 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,2,9,4] 2
def a89 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1] 0
def a90 : Tr := Tr.leaf [0,10,3,7,2] 2 [11,1] 0
def a91 : Tr := Tr.leaf [0,10,3,8,2] 2 [11,1] 0
def a92 : Tr := Tr.leaf [0,10,3] 1 [11,1,2,9,4] 2
def a93 : Tr := Tr.leaf [0,10,3,12,13] 2 [11,1,2,9,4] 2
def a94 : Tr := Tr.leaf [0,10,3,13] 2 [11,1,2,9,4] 2
def a95 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,5,6] 1
def a96 : Tr := Tr.leaf [0,1,4,6,3] 1 [11,2,9,5] 1
def a97 : Tr := Tr.leaf [0,1,4,6,3] 1 [11,2,9,5,7] 1
def a98 : Tr := Tr.leaf [0,1,4,6,3] 1 [11,2,9,5,8] 1
def a99 : Tr := Tr.leaf [0,1,4,6,3] 1 [11,2,9,5] 0
def a100 : Tr := Tr.leaf [0,1,4,7,3] 1 [11,2,9,5,6] 1
def a101 : Tr := Tr.leaf [0,1,4,8,3] 1 [11,2,9,5,6] 1
def a102 : Tr := Tr.leaf [0,1,4,10,3] 1 [11,2,9,5,6] 1
def a103 : Tr := Tr.leaf [0,10,3] 0 [11,1,2,9,5,6] 2
def a104 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,5,6] 1
def a105 : Tr := Tr.leaf [0,1,7,3] 1 [11,2,9,5,6] 1
def a106 : Tr := Tr.leaf [0,1,8,3] 1 [11,2,9,5,6] 1
def a107 : Tr := Tr.leaf [0,1,10,3] 1 [11,2,9,5,6] 1
def a108 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,4] 0
def a109 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4] 0
def a110 : Tr := Tr.leaf [0,10,3,7,2] 2 [11,1,4] 0
def a111 : Tr := Tr.leaf [0,10,3,8,2] 2 [11,1,4] 0
def a112 : Tr := Tr.leaf [0,10,3] 1 [11,1,2,9,5,6] 2
def a113 : Tr := Tr.leaf [0,10,3,12,13] 2 [11,1,2,9,5,6] 2
def a114 : Tr := Tr.leaf [0,10,3,13] 2 [11,1,2,9,5,6] 2
def a115 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,6] 1
def a116 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,7] 1
def a117 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,8] 1
def a118 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13] 0
def a119 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9] 0
def a120 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,12,13] 0
def a121 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,13] 0
def a122 : Tr := Tr.leaf [0,10,12,13] 2 [11,1,2,3] 1
def a123 : Tr := Tr.leaf [0,1,4,5,6] 2 [11,2,3] 0
def a124 : Tr := Tr.leaf [0,1,4,5,6] 3 [11,2,3] 0
def a125 : Tr := Tr.leaf [0,10,12,13,4,2,9] 0 [11,1,6,7,3] 1
def a126 : Tr := Tr.leaf [0,10,12,13,5,2,9] 0 [11,1,4,6,7,3] 1
def a127 : Tr := Tr.leaf [0,10,12,13,5,7,2,9] 0 [11,1,4,6,8,3] 1
def a128 : Tr := Tr.leaf [0,10,12,13,5,8,2,9] 0 [11,1,4,6,7,3] 1
def a129 : Tr := Tr.leaf [0,10,3,7,2] 2 [11,1,4,5,6,8] 0
def a130 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,9] 1
def a131 : Tr := Tr.leaf [0,1,6,7,3] 1 [11,2,9,4] 1
def a132 : Tr := Tr.leaf [0,1,4,6,7,3] 1 [11,2,9,5] 1
def a133 : Tr := Tr.leaf [0,1,4,6,8,3] 1 [11,2,9,5,7] 1
def a134 : Tr := Tr.leaf [0,1,4,6,7,3] 1 [11,2,9,5,8] 1
def a135 : Tr := Tr.leaf [0,1,4,6,7,3] 1 [11,2,9,5] 0
def a136 : Tr := Tr.leaf [0,1,4,5,6,9] 0 [11,2,3] 0
def a137 : Tr := Tr.leaf [0,1,4,5,6,10,12] 1 [11,2,3] 0
def a138 : Tr := Tr.leaf [0,1,3] 1 [11,2,9] 1
def a139 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,6] 1
def a140 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,7] 1
def a141 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,8] 1
def a142 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13] 1
def a143 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,4] 1
def a144 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,5,6] 1
def a145 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,6] 1
def a146 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,7] 1
def a147 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,8] 1
def a148 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13] 2
def a149 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13] 3
def a150 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13] 0
def a151 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13] 4
def a152 : Tr := Tr.leaf [0,1,3] 1 [11,2,9] 0
def a153 : Tr := Tr.leaf [0,10,3,4,5] 2 [11,1,2,9,12] 1
def a154 : Tr := Tr.leaf [0,10,3,4,5] 2 [11,1,2,9,13] 1
def a155 : Tr := Tr.leaf [0,1,4] 0 [11,2,3,5] 2
def a156 : Tr := Tr.leaf [0,1,4] 1 [11,2,3,5] 2
def a157 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9] 1
def a158 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,6] 1
def a159 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,7] 1
def a160 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,8] 1
def a161 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13] 1
def a162 : Tr := Tr.leaf [0,1] 0 [11,2,3,5] 2
def a163 : Tr := Tr.leaf [0,1,5,3] 1 [11,2,9,10,12,13,4] 1
def a164 : Tr := Tr.leaf [0,1,6,7,3] 1 [11,2,9,10,12,13,4] 1
def a165 : Tr := Tr.leaf [0,1,7,3] 1 [11,2,9,10,12,13,4] 1
def a166 : Tr := Tr.leaf [0,1,8,3] 1 [11,2,9,10,12,13,4] 1
def a167 : Tr := Tr.leaf [0,1,9] 0 [11,2,3,5] 2
def a168 : Tr := Tr.leaf [0,1,10,12] 1 [11,2,3,5] 2
def a169 : Tr := Tr.leaf [0,10,3,5] 2 [11,1] 0
def a170 : Tr := Tr.leaf [0,1,12] 1 [11,2,3,5] 2
def a171 : Tr := Tr.leaf [0,1,13] 1 [11,2,3,5] 2
def a172 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,5,6] 1
def a173 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,6] 1
def a174 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,7] 1
def a175 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,8] 1
def a176 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13] 2
def a177 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13] 3
def a178 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13] 0
def a179 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13] 4
def a180 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9] 0
def a181 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,2,9,12] 1
def a182 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,2,9,13] 1
def a183 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,4,7,8] 0
def a184 : Tr := Tr.leaf [0,10,3,5] 2 [11,1,4,8] 0
def a185 : Tr := Tr.leaf [0,1,4,9] 0 [11,2,3,5] 2
def a186 : Tr := Tr.leaf [0,1,4,10,12] 1 [11,2,3,5] 2
def a187 : Tr := Tr.leaf [0,1,4,12] 1 [11,2,3,5] 2
def a188 : Tr := Tr.leaf [0,1,4,13] 1 [11,2,3,5] 2
def a189 : Tr := Tr.leaf [0,1,4,5] 0 [11,2,3,6] 1
def a190 : Tr := Tr.leaf [0,1,4,5] 1 [11,2,3,6] 1
def a191 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,9,4] 2
def a192 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,9,5] 2
def a193 : Tr := Tr.leaf [0,2,9] 0 [11,1,4,5,3] 1
def a194 : Tr := Tr.leaf [0,3,6,7] 1 [11,1,2,9,10,12] 1
def a195 : Tr := Tr.leaf [0,4,5,3,6,7] 3 [11,1,2,9,10,12] 1
def a196 : Tr := Tr.leaf [0,5,3,6,7] 2 [11,1,2,9,10,12] 1
def a197 : Tr := Tr.leaf [0,6,2,9] 0 [11,1,4,5,3] 1
def a198 : Tr := Tr.leaf [0,7,2,9] 0 [11,1,4,5,3] 1
def a199 : Tr := Tr.leaf [0,8,2,9] 0 [11,1,4,5,3] 1
def a200 : Tr := Tr.leaf [0,9] 0 [11,1,2,3] 1
def a201 : Tr := Tr.leaf [0,1,4] 0 [11,2,3,6] 1
def a202 : Tr := Tr.leaf [0,1,4] 1 [11,2,3,6] 1
def a203 : Tr := Tr.leaf [0,1] 0 [11,2,3,6] 1
def a204 : Tr := Tr.leaf [0,1,9] 0 [11,2,3,6] 1
def a205 : Tr := Tr.leaf [0,1,10,12] 1 [11,2,3,6] 1
def a206 : Tr := Tr.leaf [0,10,3,6,2] 0 [11,1] 0
def a207 : Tr := Tr.leaf [0,1,12] 1 [11,2,3,6] 1
def a208 : Tr := Tr.leaf [0,1,13] 1 [11,2,3,6] 1
def a209 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,5] 1
def a210 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13] 1
def a211 : Tr := Tr.leaf [0,1,4,6,7,3] 1 [11,2,9,10,12,13,5] 1
def a212 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13,6] 1
def a213 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13,7] 1
def a214 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13,8] 1
def a215 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13] 2
def a216 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13] 3
def a217 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13] 4
def a218 : Tr := Tr.leaf [0,10,3,6,2] 0 [11,1,4,7,8] 0
def a219 : Tr := Tr.leaf [0,10,3,6,2] 0 [11,1,4,8] 0
def a220 : Tr := Tr.leaf [0,1,4,9] 0 [11,2,3,6] 1
def a221 : Tr := Tr.leaf [0,1,4,10,12] 1 [11,2,3,6] 1
def a222 : Tr := Tr.leaf [0,10,3,6,2] 0 [11,1,4] 0
def a223 : Tr := Tr.leaf [0,1,4,12] 1 [11,2,3,6] 1
def a224 : Tr := Tr.leaf [0,1,4,13] 1 [11,2,3,6] 1
def a225 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2] 1
def a226 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,4] 2
def a227 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,5] 2
def a228 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,6] 1
def a229 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,7] 1
def a230 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,8] 1
def a231 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4,7,8] 0
def a232 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4,8] 0
def a233 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2] 0
def a234 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,12] 1
def a235 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,13] 1
def a236 : Tr := Tr.leaf [0,10] 0 [11,1,2,3] 1
def a237 : Tr := Tr.leaf [0,12,13,3,6,7] 3 [11,1,2,9,10] 1
def a238 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10] 1
def a239 : Tr := Tr.leaf [0,12,13,3,6,7] 3 [11,1,2,9,10,4] 2
def a240 : Tr := Tr.leaf [0,12,13,3,6,7] 3 [11,1,2,9,10,5] 2
def a241 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,6] 1
def a242 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,7] 1
def a243 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,8] 1
def a244 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10] 2
def a245 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10] 0
def a246 : Tr := Tr.leaf [0,10,12] 0 [11,1,2,3] 1
def a247 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12] 1
def a248 : Tr := Tr.leaf [0,12,3,6,7] 2 [11,1,2,9,10,13] 1
def a249 : Tr := Tr.leaf [0,12,4,5,3,6,7] 4 [11,1,2,9,10,13] 1
def a250 : Tr := Tr.leaf [0,12,5,3,6,7] 3 [11,1,2,9,10,13] 1
def a251 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,6] 1
def a252 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,7] 1
def a253 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,8] 1
def a254 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12] 2
def a255 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12] 3
def a256 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12] 0
def a257 : Tr := Tr.leaf [0,13,3,6,7] 2 [11,1,2,9,10,12] 1
def a258 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,9,12] 1
def a259 : Tr := Tr.leaf [0,10,3,6,7] 2 [11,1,2,9,13] 1
def a260 : Tr := Tr.leaf [0,1,4,5] 2 [11,2,3,6] 1
def a261 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4,5,7,8] 0
def a262 : Tr := Tr.leaf [0,10,3,6,2] 2 [11,1,4,5,8] 0
def a263 : Tr := Tr.leaf [0,1,4,5,9] 0 [11,2,3,6] 1
def a264 : Tr := Tr.leaf [0,1,4,5,10,12] 1 [11,2,3,6] 1
def a265 : Tr := Tr.leaf [0,1,4,5,12] 1 [11,2,3,6] 1
def a266 : Tr := Tr.leaf [0,1,4,5,13] 1 [11,2,3,6] 1
def a267 : Tr := Tr.leaf [0,10,3,7,2] 2 [11,1,4,5,6] 0
def a268 : Tr := Tr.leaf [0,10,3,8,2] 2 [11,1,4,5,6] 0
def a269 : Tr := Tr.leaf [0,1,4,5,6,12] 1 [11,2,3] 0
def a270 : Tr := Tr.leaf [0,1,4,5,6,13] 1 [11,2,3] 0
def a271 : Tr := Tr.leaf [0,1,2,9] 0 [11,3] 0
def a272 : Tr := Tr.leaf [0,1,2,3] 1 [11,4,5,6,7,8] 0
def a273 : Tr := Tr.leaf [0,1,2,3] 1 [11,5,6,7,8] 0
def a274 : Tr := Tr.leaf [0,1,2,3] 1 [11,6,7,8] 0
def a275 : Tr := Tr.leaf [0,1,2,3] 1 [11,7,8] 0
def a276 : Tr := Tr.leaf [0,1,2,3] 1 [11,8] 0
def a277 : Tr := Tr.leaf [0,1,2] 0 [11,9,3] 0
def a278 : Tr := Tr.leaf [0,1,2] 1 [11,9,3] 0
def a279 : Tr := Tr.leaf [0,1,2,4] 2 [11,9,3] 0
def a280 : Tr := Tr.leaf [0,1,2,5,6] 2 [11,9,3] 0
def a281 : Tr := Tr.leaf [0,1,2,6] 2 [11,9,3] 0
def a282 : Tr := Tr.leaf [0,1,2,7] 2 [11,9,3] 0
def a283 : Tr := Tr.leaf [0,1,2,8] 2 [11,9,3] 0
def a284 : Tr := Tr.leaf [0,1,2,10,12] 1 [11,9,3] 0
def a285 : Tr := Tr.leaf [0,1,2,12] 1 [11,9,3] 0
def a286 : Tr := Tr.leaf [0,1,2,13] 1 [11,9,3] 0
def a287 : Tr := Tr.leaf [0,1,2,9] 0 [11,10,3] 0
def a288 : Tr := Tr.leaf [0,1,2,9] 0 [11,12,13,3] 0
def a289 : Tr := Tr.leaf [0,1,2,9] 0 [11,13,3] 0
def a290 : Tr := Tr.leaf [0,1,4,5,6,7] 2 [11,2,3] 0
def a291 : Tr := Tr.leaf [0,1,4,5,6,7] 3 [11,2,3] 0
def a292 : Tr := Tr.leaf [0,1,4,5,6,7] 4 [11,2,3] 0
def a293 : Tr := Tr.leaf [0,1,4,5,6,7,9] 0 [11,2,3] 0
def a294 : Tr := Tr.leaf [0,1,4,5,6,7,10,12] 1 [11,2,3] 0
def a295 : Tr := Tr.leaf [0,10,12,13,5,7,8,2,9] 0 [11,1,4,6,3] 1
def a296 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,4,5] 0
def a297 : Tr := Tr.leaf [0,10,3,8,2] 2 [11,1,4,5,6,7] 0
def a298 : Tr := Tr.leaf [0,10,12,13,7,8,2,9] 0 [11,1,4,5,3] 1
def a299 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,2,9,4] 2
def a300 : Tr := Tr.leaf [0,1,4,6,3] 1 [11,2,9,5,7,8] 1
def a301 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,2,9,5,6] 2
def a302 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,7,8] 1
def a303 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,7,8] 1
def a304 : Tr := Tr.leaf [0,1,3] 1 [11,2,9,10,12,13,7,8] 1
def a305 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,7,8] 1
def a306 : Tr := Tr.leaf [0,1,4,3] 1 [11,2,9,10,12,13,7,8] 1
def a307 : Tr := Tr.leaf [0,7,3,6] 1 [11,1,2,9,10,12] 1
def a308 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,13,7,8] 1
def a309 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,7,8] 1
def a310 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,7,8] 1
def a311 : Tr := Tr.leaf [0,1,4,5,3] 1 [11,2,9,10,12,7,8] 1
def a312 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,4,5,6,8] 0
def a313 : Tr := Tr.leaf [0,10,3,7] 2 [11,1,4,5,6] 0
def a314 : Tr := Tr.leaf [0,1,2,7,8] 2 [11,9,3] 0
def a315 : Tr := Tr.leaf [0,1,4,5,6,7,12] 1 [11,2,3] 0
def a316 : Tr := Tr.leaf [0,1,4,5,6,7,13] 1 [11,2,3] 0
def a317 : Tr := Tr.leaf [0,1,4,5,6,7,8,12] 1 [11,2,3] 0
def a318 : Tr := Tr.leaf [0,1,4,5,6,7,8,13] 1 [11,2,3] 0

def T1 : Tr :=
(B 9 1 (B 3 0 a71
(B 3 2 a37
(B 3 4 a72
(B 3 5 a73
(B 3 6 a74
(B 3 7 a75
(B 3 8 a76
(B 3 9 a53
(B 3 10 a77
(B 3 12 a78
(B 3 13 a79
(X 3))))))))))))
(B 9 2 a80
(B 9 4 (B 1 0 a14
(B 1 3 a81
(B 1 5 a82
(B 1 6 a83
(B 1 7 a84
(B 1 8 a85
(B 1 9 a20
(B 1 10 a86
(B 1 11 (B 3 0 a87
(B 3 2 a37
(B 3 4 a46
(B 3 5 a88
(B 3 6 a89
(B 3 7 a90
(B 3 8 a91
(B 3 9 a53
(B 3 10 a92
(B 3 12 a93
(B 3 13 a94
(X 3))))))))))))
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 9 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a95
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a96
(B 5 4 a31
(B 5 7 a97
(B 5 8 a98
(B 5 9 a34
(B 5 10 a35
(B 5 11 a99
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a100
(B 4 8 a101
(B 4 9 a61
(B 4 10 a102
(B 4 11 (B 3 0 a103
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a104
(B 1 5 a40
(B 1 6 a41
(B 1 7 a105
(B 1 8 a106
(B 1 9 a44
(B 1 10 a107
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a108
(B 3 6 a109
(B 3 7 a110
(B 3 8 a111
(B 3 9 a53
(B 3 10 a112
(B 3 12 a113
(B 3 13 a114
(X 3))))))))))))
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 9 6 a115
(B 9 7 a116
(B 9 8 a117
(B 9 10 a118
(B 9 11 a119
(B 9 12 a120
(B 9 13 a121
(X 9))))))))))))

def T2 : Tr :=
(B 9 1 (B 3 0 a71
(B 3 2 a37
(B 3 4 a72
(B 3 5 a73
(B 3 6 a130
(B 3 7 a129
(B 3 8 a76
(B 3 9 a53
(B 3 10 a77
(B 3 12 a78
(B 3 13 a79
(X 3))))))))))))
(B 9 2 a80
(B 9 4 (B 1 0 a14
(B 1 3 a81
(B 1 5 a82
(B 1 6 a131
(B 1 7 a84
(B 1 8 a85
(B 1 9 a20
(B 1 10 a86
(B 1 11 (B 3 0 a87
(B 3 2 a37
(B 3 4 a46
(B 3 5 a88
(B 3 6 a89
(B 3 7 a129
(B 3 8 a91
(B 3 9 a53
(B 3 10 a92
(B 3 12 a93
(B 3 13 a94
(X 3))))))))))))
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 9 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a95
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a132
(B 5 4 a31
(B 5 7 a133
(B 5 8 a134
(B 5 9 a34
(B 5 10 a35
(B 5 11 a135
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a100
(B 4 8 a101
(B 4 9 a61
(B 4 10 a102
(B 4 11 (B 3 0 a103
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a104
(B 1 5 a40
(B 1 6 a41
(B 1 7 a105
(B 1 8 a106
(B 1 9 a44
(B 1 10 a107
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a108
(B 3 6 a109
(B 3 7 a129
(B 3 8 a111
(B 3 9 a53
(B 3 10 a112
(B 3 12 a113
(B 3 13 a114
(X 3))))))))))))
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 9 6 a115
(B 9 7 a116
(B 9 8 a117
(B 9 10 a118
(B 9 11 a119
(B 9 12 a120
(B 9 13 a121
(X 9))))))))))))

def T3 : Tr :=
(B 2 0 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a174
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a213
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a218
(B 4 8 a219
(B 4 9 a220
(B 4 10 a221
(B 4 11 a222
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 1 a225
(B 2 4 a226
(B 2 5 a227
(B 2 6 a228
(B 2 7 a229
(B 2 8 a230
(B 2 10 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a174
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a213
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a231
(B 4 8 a232
(B 4 9 a220
(B 4 10 a221
(B 4 11 a109
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 11 a233
(B 2 12 a234
(B 2 13 a235
(X 2))))))))))))

def T4 : Tr :=
(B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 (B 9 1 a72
(B 9 2 a138
(B 9 4 a81
(B 9 5 a104
(B 9 6 a139
(B 9 7 a140
(B 9 8 a141
(B 9 10 (B 13 0 a12
(B 13 2 a142
(B 13 4 a143
(B 13 5 a144
(B 13 6 a145
(B 13 7 a146
(B 13 8 a147
(B 13 9 a148
(B 13 10 a149
(B 13 11 a150
(B 13 12 a151
(X 13))))))))))))
(B 9 11 a152
(B 9 12 a153
(B 9 13 a154
(X 9))))))))))))
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 (B 4 0 a155
(B 4 1 a156
(B 4 3 (B 9 1 a73
(B 9 2 a157
(B 9 4 a88
(B 9 5 a95
(B 9 6 a158
(B 9 7 a159
(B 9 8 a160
(B 9 10 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a162
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a167
(B 1 10 a168
(B 1 11 a169
(B 1 12 a170
(B 1 13 a171
(X 1))))))))))))
(B 13 5 a172
(B 13 6 a173
(B 13 7 a174
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 9 11 a180
(B 9 12 a181
(B 9 13 a182
(X 9))))))))))))
(B 4 6 a49
(B 4 7 a183
(B 4 8 a184
(B 4 9 a185
(B 4 10 a186
(B 4 11 a108
(B 4 12 a187
(B 4 13 a188
(X 4))))))))))))
(B 3 6 (B 5 0 a189
(B 5 1 a190
(B 5 2 (B 9 1 a130
(B 9 2 a80
(B 9 4 a191
(B 9 5 a192
(B 9 6 a115
(B 9 7 a116
(B 9 8 a117
(B 9 10 (B 0 2 a193
(B 0 3 a194
(B 0 4 a195
(B 0 5 a196
(B 0 6 a197
(B 0 7 a198
(B 0 8 a199
(B 0 9 a200
(B 0 11 T3
(B 0 12 (B 10 0 a236
(B 10 1 a237
(B 10 2 a238
(B 10 4 a239
(B 10 5 a240
(B 10 6 a241
(B 10 7 a242
(B 10 8 a243
(B 10 9 a244
(B 10 11 a245
(B 10 13 (B 12 0 a246
(B 12 2 a247
(B 12 3 a248
(B 12 4 a249
(B 12 5 a250
(B 12 6 a251
(B 12 7 a252
(B 12 8 a253
(B 12 9 a254
(B 12 10 a255
(B 12 11 a256
(X 12))))))))))))
(X 10))))))))))))
(B 0 13 a257
(X 0))))))))))))
(B 9 11 a119
(B 9 12 a258
(B 9 13 a259
(X 9))))))))))))
(B 5 4 a260
(B 5 7 a261
(B 5 8 a262
(B 5 9 a263
(B 5 10 a264
(B 5 11 a50
(B 5 12 a265
(B 5 13 a266
(X 5))))))))))))
(B 3 7 a267
(B 3 8 a268
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))

def T5 : Tr :=
(B 6 0 a10
(B 6 1 a11
(B 6 3 (B 13 0 a12
(B 13 2 a13
(B 13 4 (B 1 0 a14
(B 1 3 a15
(B 1 5 a16
(B 1 6 a17
(B 1 7 a18
(B 1 8 a19
(B 1 9 a20
(B 1 10 a21
(B 1 11 a22
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 13 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a27
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a30
(B 5 4 a31
(B 5 7 a32
(B 5 8 a33
(B 5 9 a34
(B 5 10 a35
(B 5 11 (B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a39
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a49
(B 3 6 a50
(B 3 7 a51
(B 3 8 a52
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a59
(B 4 8 a60
(B 4 9 a61
(B 4 10 a62
(B 4 11 a63
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 13 6 a66
(B 13 7 a67
(B 13 8 a68
(B 13 9 a69
(B 13 10 a70
(B 13 11 T1
(B 13 12 a122
(X 13))))))))))))
(B 6 4 a123
(B 6 5 a124
(B 6 8 (B 13 0 a12
(B 13 2 a13
(B 13 4 (B 1 0 a14
(B 1 3 a15
(B 1 5 a16
(B 1 6 a125
(B 1 7 a18
(B 1 8 a19
(B 1 9 a20
(B 1 10 a21
(B 1 11 a22
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 13 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a27
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a126
(B 5 4 a31
(B 5 7 a127
(B 5 8 a128
(B 5 9 a34
(B 5 10 a35
(B 5 11 (B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a39
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a49
(B 3 6 a50
(B 3 7 a129
(B 3 8 a52
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a59
(B 4 8 a60
(B 4 9 a61
(B 4 10 a62
(B 4 11 a63
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 13 6 a66
(B 13 7 a67
(B 13 8 a68
(B 13 9 a69
(B 13 10 a70
(B 13 11 T2
(B 13 12 a122
(X 13))))))))))))
(B 6 9 a136
(B 6 10 a137
(B 6 11 T4
(B 6 12 a269
(B 6 13 a270
(X 6))))))))))))

def T6 : Tr :=
(B 9 1 (B 3 0 a71
(B 3 2 a37
(B 3 4 a72
(B 3 5 a73
(B 3 6 a74
(B 3 7 a75
(B 3 8 a297
(B 3 9 a53
(B 3 10 a77
(B 3 12 a78
(B 3 13 a79
(X 3))))))))))))
(B 9 2 a80
(B 9 4 (B 1 0 a14
(B 1 3 a81
(B 1 5 a82
(B 1 6 a83
(B 1 7 a84
(B 1 8 a85
(B 1 9 a20
(B 1 10 a86
(B 1 11 (B 3 0 a87
(B 3 2 a37
(B 3 4 a46
(B 3 5 a88
(B 3 6 a89
(B 3 7 a299
(B 3 8 a297
(B 3 9 a53
(B 3 10 a92
(B 3 12 a93
(B 3 13 a94
(X 3))))))))))))
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 9 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a95
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a96
(B 5 4 a31
(B 5 7 a300
(B 5 8 a98
(B 5 9 a34
(B 5 10 a35
(B 5 11 a99
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a100
(B 4 8 a101
(B 4 9 a61
(B 4 10 a102
(B 4 11 (B 3 0 a103
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a104
(B 1 5 a40
(B 1 6 a41
(B 1 7 a105
(B 1 8 a106
(B 1 9 a44
(B 1 10 a107
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a108
(B 3 6 a109
(B 3 7 a301
(B 3 8 a297
(B 3 9 a53
(B 3 10 a112
(B 3 12 a113
(B 3 13 a114
(X 3))))))))))))
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 9 6 a115
(B 9 7 a302
(B 9 8 a117
(B 9 10 a118
(B 9 11 a119
(B 9 12 a120
(B 9 13 a121
(X 9))))))))))))

def T7 : Tr :=
(B 2 0 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a308
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a218
(B 4 8 a219
(B 4 9 a220
(B 4 10 a221
(B 4 11 a222
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 1 a225
(B 2 4 a226
(B 2 5 a227
(B 2 6 a228
(B 2 7 a309
(B 2 8 a230
(B 2 10 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a308
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a231
(B 4 8 a232
(B 4 9 a220
(B 4 10 a221
(B 4 11 a109
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 11 a233
(B 2 12 a234
(B 2 13 a235
(X 2))))))))))))

def T8 : Tr :=
(B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 (B 9 1 a72
(B 9 2 a138
(B 9 4 a81
(B 9 5 a104
(B 9 6 a139
(B 9 7 a303
(B 9 8 a141
(B 9 10 (B 13 0 a12
(B 13 2 a142
(B 13 4 a143
(B 13 5 a144
(B 13 6 a145
(B 13 7 a304
(B 13 8 a147
(B 13 9 a148
(B 13 10 a149
(B 13 11 a150
(B 13 12 a151
(X 13))))))))))))
(B 9 11 a152
(B 9 12 a153
(B 9 13 a154
(X 9))))))))))))
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 (B 4 0 a155
(B 4 1 a156
(B 4 3 (B 9 1 a73
(B 9 2 a157
(B 9 4 a88
(B 9 5 a95
(B 9 6 a158
(B 9 7 a305
(B 9 8 a160
(B 9 10 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a162
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a167
(B 1 10 a168
(B 1 11 a169
(B 1 12 a170
(B 1 13 a171
(X 1))))))))))))
(B 13 5 a172
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 9 11 a180
(B 9 12 a181
(B 9 13 a182
(X 9))))))))))))
(B 4 6 a49
(B 4 7 a183
(B 4 8 a184
(B 4 9 a185
(B 4 10 a186
(B 4 11 a108
(B 4 12 a187
(B 4 13 a188
(X 4))))))))))))
(B 3 6 (B 5 0 a189
(B 5 1 a190
(B 5 2 (B 9 1 a130
(B 9 2 a80
(B 9 4 a191
(B 9 5 a192
(B 9 6 a115
(B 9 7 a302
(B 9 8 a117
(B 9 10 (B 0 2 a193
(B 0 3 a194
(B 0 4 a195
(B 0 5 a196
(B 0 6 a197
(B 0 7 a307
(B 0 8 a199
(B 0 9 a200
(B 0 11 T7
(B 0 12 (B 10 0 a236
(B 10 1 a237
(B 10 2 a238
(B 10 4 a239
(B 10 5 a240
(B 10 6 a241
(B 10 7 a310
(B 10 8 a243
(B 10 9 a244
(B 10 11 a245
(B 10 13 (B 12 0 a246
(B 12 2 a247
(B 12 3 a248
(B 12 4 a249
(B 12 5 a250
(B 12 6 a251
(B 12 7 a311
(B 12 8 a253
(B 12 9 a254
(B 12 10 a255
(B 12 11 a256
(X 12))))))))))))
(X 10))))))))))))
(B 0 13 a257
(X 0))))))))))))
(B 9 11 a119
(B 9 12 a258
(B 9 13 a259
(X 9))))))))))))
(B 5 4 a260
(B 5 7 a261
(B 5 8 a262
(B 5 9 a263
(B 5 10 a264
(B 5 11 a50
(B 5 12 a265
(B 5 13 a266
(X 5))))))))))))
(B 3 7 a312
(B 3 8 a297
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))

def T9 : Tr :=
(B 2 0 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a206
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a308
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a218
(B 4 8 a219
(B 4 9 a220
(B 4 10 a221
(B 4 11 a222
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 1 a225
(B 2 4 a226
(B 2 5 a227
(B 2 6 a228
(B 2 7 a309
(B 2 8 a230
(B 2 10 (B 4 0 a201
(B 4 1 a202
(B 4 3 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a209
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 4 6 (B 13 0 a12
(B 13 2 a210
(B 13 4 (B 1 0 a203
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a204
(B 1 10 a205
(B 1 11 a89
(B 1 12 a207
(B 1 13 a208
(X 1))))))))))))
(B 13 5 a211
(B 13 6 a212
(B 13 7 a308
(B 13 8 a214
(B 13 9 a215
(B 13 10 a216
(B 13 11 a118
(B 13 12 a217
(X 13))))))))))))
(B 4 7 a231
(B 4 8 a232
(B 4 9 a220
(B 4 10 a221
(B 4 11 a109
(B 4 12 a223
(B 4 13 a224
(X 4))))))))))))
(B 2 11 a233
(B 2 12 a234
(B 2 13 a235
(X 2))))))))))))

def T10 : Tr :=
(B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 (B 9 1 a72
(B 9 2 a138
(B 9 4 a81
(B 9 5 a104
(B 9 6 a139
(B 9 7 a303
(B 9 8 a141
(B 9 10 (B 13 0 a12
(B 13 2 a142
(B 13 4 a143
(B 13 5 a144
(B 13 6 a145
(B 13 7 a304
(B 13 8 a147
(B 13 9 a148
(B 13 10 a149
(B 13 11 a150
(B 13 12 a151
(X 13))))))))))))
(B 9 11 a152
(B 9 12 a153
(B 9 13 a154
(X 9))))))))))))
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 (B 4 0 a155
(B 4 1 a156
(B 4 3 (B 9 1 a73
(B 9 2 a157
(B 9 4 a88
(B 9 5 a95
(B 9 6 a158
(B 9 7 a305
(B 9 8 a160
(B 9 10 (B 13 0 a12
(B 13 2 a161
(B 13 4 (B 1 0 a162
(B 1 3 a143
(B 1 5 a163
(B 1 6 a164
(B 1 7 a165
(B 1 8 a166
(B 1 9 a167
(B 1 10 a168
(B 1 11 a169
(B 1 12 a170
(B 1 13 a171
(X 1))))))))))))
(B 13 5 a172
(B 13 6 a173
(B 13 7 a306
(B 13 8 a175
(B 13 9 a176
(B 13 10 a177
(B 13 11 a178
(B 13 12 a179
(X 13))))))))))))
(B 9 11 a180
(B 9 12 a181
(B 9 13 a182
(X 9))))))))))))
(B 4 6 a49
(B 4 7 a183
(B 4 8 a184
(B 4 9 a185
(B 4 10 a186
(B 4 11 a108
(B 4 12 a187
(B 4 13 a188
(X 4))))))))))))
(B 3 6 (B 5 0 a189
(B 5 1 a190
(B 5 2 (B 9 1 a130
(B 9 2 a80
(B 9 4 a191
(B 9 5 a192
(B 9 6 a115
(B 9 7 a302
(B 9 8 a117
(B 9 10 (B 0 2 a193
(B 0 3 a194
(B 0 4 a195
(B 0 5 a196
(B 0 6 a197
(B 0 7 a307
(B 0 8 a199
(B 0 9 a200
(B 0 11 T9
(B 0 12 (B 10 0 a236
(B 10 1 a237
(B 10 2 a238
(B 10 4 a239
(B 10 5 a240
(B 10 6 a241
(B 10 7 a310
(B 10 8 a243
(B 10 9 a244
(B 10 11 a245
(B 10 13 (B 12 0 a246
(B 12 2 a247
(B 12 3 a248
(B 12 4 a249
(B 12 5 a250
(B 12 6 a251
(B 12 7 a311
(B 12 8 a253
(B 12 9 a254
(B 12 10 a255
(B 12 11 a256
(X 12))))))))))))
(X 10))))))))))))
(B 0 13 a257
(X 0))))))))))))
(B 9 11 a119
(B 9 12 a258
(B 9 13 a259
(X 9))))))))))))
(B 5 4 a260
(B 5 7 a261
(B 5 8 a262
(B 5 9 a263
(B 5 10 a264
(B 5 11 a50
(B 5 12 a265
(B 5 13 a266
(X 5))))))))))))
(B 3 7 a313
(B 3 8 a297
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))

def T11 : Tr :=
(B 6 0 a10
(B 6 1 a11
(B 6 3 (B 13 0 a12
(B 13 2 a13
(B 13 4 (B 1 0 a14
(B 1 3 a15
(B 1 5 a16
(B 1 6 a17
(B 1 7 a18
(B 1 8 a19
(B 1 9 a20
(B 1 10 a21
(B 1 11 a22
(B 1 12 a23
(B 1 13 a24
(X 1))))))))))))
(B 13 5 (B 4 0 a25
(B 4 1 a26
(B 4 3 a27
(B 4 6 (B 5 0 a28
(B 5 1 a29
(B 5 2 a30
(B 5 4 a31
(B 5 7 a295
(B 5 8 a33
(B 5 9 a34
(B 5 10 a35
(B 5 11 (B 3 0 a36
(B 3 2 a37
(B 3 4 (B 1 0 a38
(B 1 3 a39
(B 1 5 a40
(B 1 6 a41
(B 1 7 a42
(B 1 8 a43
(B 1 9 a44
(B 1 10 a45
(B 1 11 a46
(B 1 12 a47
(B 1 13 a48
(X 1))))))))))))
(B 3 5 a49
(B 3 6 a50
(B 3 7 a296
(B 3 8 a297
(B 3 9 a53
(B 3 10 a54
(B 3 12 a55
(B 3 13 a56
(X 3))))))))))))
(B 5 12 a57
(B 5 13 a58
(X 5))))))))))))
(B 4 7 a59
(B 4 8 a60
(B 4 9 a61
(B 4 10 a62
(B 4 11 a63
(B 4 12 a64
(B 4 13 a65
(X 4))))))))))))
(B 13 6 a66
(B 13 7 a298
(B 13 8 a68
(B 13 9 a69
(B 13 10 a70
(B 13 11 T6
(B 13 12 a122
(X 13))))))))))))
(B 6 4 a123
(B 6 5 a124
(B 6 8 T8
(B 6 9 a136
(B 6 10 a137
(B 6 11 T10
(B 6 12 a269
(B 6 13 a270
(X 6))))))))))))

def T0 : Tr :=
(B 8 0 a0
(B 8 1 a1
(B 8 4 a2
(B 8 5 a3
(B 8 6 a4
(B 8 7 a5
(B 8 9 a6
(B 8 10 a7
(B 8 11 (B 7 0 a8
(B 7 1 a9
(B 7 2 (B 11 0 T5
(B 11 3 a271
(B 11 4 a272
(B 11 5 a273
(B 11 6 a274
(B 11 7 a275
(B 11 8 a276
(B 11 9 (B 2 0 a277
(B 2 1 a278
(B 2 4 a279
(B 2 5 a280
(B 2 6 a281
(B 2 7 a282
(B 2 8 a283
(B 2 10 a284
(B 2 11 a233
(B 2 12 a285
(B 2 13 a286
(X 2))))))))))))
(B 11 10 a287
(B 11 12 a288
(B 11 13 a289
(X 11))))))))))))
(B 7 4 a290
(B 7 5 a291
(B 7 6 a292
(B 7 9 a293
(B 7 10 a294
(B 7 11 (B 11 0 T11
(B 11 3 a271
(B 11 4 a272
(B 11 5 a273
(B 11 6 a274
(B 11 7 a275
(B 11 8 a276
(B 11 9 (B 2 0 a277
(B 2 1 a278
(B 2 4 a279
(B 2 5 a280
(B 2 6 a281
(B 2 7 a314
(B 2 8 a283
(B 2 10 a284
(B 2 11 a233
(B 2 12 a285
(B 2 13 a286
(X 2))))))))))))
(B 11 10 a287
(B 11 12 a288
(B 11 13 a289
(X 11))))))))))))
(B 7 12 a315
(B 7 13 a316
(X 7))))))))))))
(B 8 12 a317
(B 8 13 a318
(X 8))))))))))))

theorem T0_ok : chk N0 14 0 11 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29861_aux

open PEqualNP.Outside.L_lib_29861_aux in
theorem PEqualNP.Outside.L_lib_29861 : (
  let N : List (List ℕ) := [[1, 10], [2, 4], [3, 9], [1, 11], [2, 5], [3, 6], [2, 7], [3, 8], [2, 3], [0, 3], [3, 12], [1, 2], [1, 13], [1, 3]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 14 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 14 0 11 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
