import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30119_aux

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

def N0 : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 7), (1, 2), (1, 9), (2, 3), (2, 11), (3, 4), (3, 5), (4, 5), (4, 12), (5, 0), (5, 6), (6, 0), (6, 13), (7, 1), (7, 8), (8, 1), (8, 2), (9, 2), (9, 10), (10, 2), (10, 3), (11, 3), (11, 4), (12, 5), (12, 6), (13, 0), (13, 1)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [4,12,6,13,2,11] 0 [7,1,9,10,3,5,0] 1
def a1 : Tr := Tr.leaf [4,5,6,13,3] 0 [7,1,9,10,0] 1
def a2 : Tr := Tr.leaf [4,5,6,13,3] 0 [7,1,9,10] 1
def a3 : Tr := Tr.leaf [4,12,6,13,1,9,10] 0 [7,8,2,3,5,0] 0
def a4 : Tr := Tr.leaf [4,12,6,13,3] 0 [7,1,9,10,5,0] 1
def a5 : Tr := Tr.leaf [4,12,6,13,1,9,10] 2 [7,8,2,3,5,0] 0
def a6 : Tr := Tr.leaf [4,5,6,13,3] 0 [7,1,9,10] 0
def a7 : Tr := Tr.leaf [4,5,6,13,3] 0 [7,1,9,10,8] 1
def a8 : Tr := Tr.leaf [4,5,6,13,3] 0 [7,1,9,10] 2
def a9 : Tr := Tr.leaf [4,12,6,13,1,9,10,11] 0 [7,8,2,3,5,0] 0
def a10 : Tr := Tr.leaf [4,12,6,13,1,9,10] 1 [7,8,2,3,5,0] 0
def a11 : Tr := Tr.leaf [4,12,6,13,1,9,10] 3 [7,8,2,3,5,0] 0
def a12 : Tr := Tr.leaf [4,12,6,13] 0 [7,1,2,3,5,0] 1
def a13 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,0] 1
def a14 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9] 1
def a15 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,10,0] 1
def a16 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,10] 1
def a17 : Tr := Tr.leaf [4,5,6,13,1,9,3] 0 [7,8,2,11,0] 0
def a18 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,11] 1
def a19 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11] 2
def a20 : Tr := Tr.leaf [4,12,6,13,1,9,3] 0 [7,8,2,11,5,0] 0
def a21 : Tr := Tr.leaf [4,0,1,9,3] 0 [7,8,2,11,6,13,5] 4
def a22 : Tr := Tr.leaf [4,1,9,3] 0 [7,8,2,11,6,0] 0
def a23 : Tr := Tr.leaf [4,2,3] 0 [7,1,9,10,5,0] 1
def a24 : Tr := Tr.leaf [4,3] 0 [7,1,2,11,6,0] 1
def a25 : Tr := Tr.leaf [4,12,0,1,9,3] 0 [7,8,2,11,6,13,5] 4
def a26 : Tr := Tr.leaf [4,12,1,9,3] 0 [7,8,2,11,6,0] 0
def a27 : Tr := Tr.leaf [4,12,2,3] 0 [7,1,9,10,5,0] 1
def a28 : Tr := Tr.leaf [4,12,3] 0 [7,1,2,11,6,0] 1
def a29 : Tr := Tr.leaf [4,12] 0 [7,1,2,3,5,0] 1
def a30 : Tr := Tr.leaf [4,5,6,13,1,9,10] 1 [7,8,2,3,0] 0
def a31 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,3] 1
def a32 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3] 2
def a33 : Tr := Tr.leaf [4,5,1,9,3] 0 [7,8,2,11,6,0] 0
def a34 : Tr := Tr.leaf [4,5,2,11] 0 [7,1,9,3,6,0] 1
def a35 : Tr := Tr.leaf [4,5,3] 0 [7,1,2,11,6,0] 1
def a36 : Tr := Tr.leaf [4,5] 0 [7,1,2,3,6,0] 1
def a37 : Tr := Tr.leaf [4,5,0,2,11] 0 [7,1,9,3,6,13] 1
def a38 : Tr := Tr.leaf [4,5,0,3] 0 [7,1,2,11,6,13] 1
def a39 : Tr := Tr.leaf [4,5,0] 0 [7,1,2,3,6,13] 1
def a40 : Tr := Tr.leaf [4,5,0] 1 [7,1,2,3,6,13] 1
def a41 : Tr := Tr.leaf [4,6,0] 1 [7,1,2,3,5] 0
def a42 : Tr := Tr.leaf [4,5,0,8,2,11] 0 [7,1,9,3,6,13] 1
def a43 : Tr := Tr.leaf [4,5,0,9,3] 0 [7,1,2,11,6,13] 1
def a44 : Tr := Tr.leaf [4,5,0,10,2,11] 0 [7,1,9,3,6,13] 1
def a45 : Tr := Tr.leaf [4,5,0,11] 0 [7,1,2,3,6,13] 1
def a46 : Tr := Tr.leaf [4,5,0,12] 1 [7,1,2,3,6,13] 1
def a47 : Tr := Tr.leaf [4,6,0,13] 2 [7,1,2,3,5] 0
def a48 : Tr := Tr.leaf [4,5,8,2,11] 0 [7,1,9,3,6,0] 1
def a49 : Tr := Tr.leaf [4,5,9,3] 0 [7,1,2,11,6,0] 1
def a50 : Tr := Tr.leaf [4,5,10,2,11] 0 [7,1,9,3,6,0] 1
def a51 : Tr := Tr.leaf [4,5,11] 0 [7,1,2,3,6,0] 1
def a52 : Tr := Tr.leaf [4,5,12] 1 [7,1,2,3,6,0] 1
def a53 : Tr := Tr.leaf [4,5,13,1,9,3] 0 [7,8,2,11,6,0] 0
def a54 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3] 0
def a55 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3] 1
def a56 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,3,9] 2
def a57 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,3,10] 2
def a58 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3,11] 3
def a59 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3,12] 0
def a60 : Tr := Tr.leaf [4,5,6,1,9,10] 1 [7,8,2,3,13,0] 0
def a61 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6] 2
def a62 : Tr := Tr.leaf [4,6,3] 0 [7,1,9,10,5,0] 1
def a63 : Tr := Tr.leaf [4,5,6] 0 [7,1,2,3,13,0] 1
def a64 : Tr := Tr.leaf [4,5,6] 1 [7,1,2,3,13,0] 1
def a65 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6] 0
def a66 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6] 1
def a67 : Tr := Tr.leaf [4,5,6,9,10] 1 [7,1,2,3,13,0] 1
def a68 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6,10] 2
def a69 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6] 3
def a70 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,6,12] 4
def a71 : Tr := Tr.leaf [4,12,8,2,3] 0 [7,1,9,10,5,0] 1
def a72 : Tr := Tr.leaf [4,12,9,3] 0 [7,1,2,11,6,0] 1
def a73 : Tr := Tr.leaf [4,12,10,2,11] 0 [7,1,9,3,5,0] 1
def a74 : Tr := Tr.leaf [4,12,11,3] 0 [7,1,9,10,5,0] 1
def a75 : Tr := Tr.leaf [4,12,13,1,9,3] 0 [7,8,2,11,6,0] 0
def a76 : Tr := Tr.leaf [4,12,6,0] 2 [7,1,2,3,5] 0
def a77 : Tr := Tr.leaf [4,12,6,0,13] 3 [7,1,2,3,5] 0
def a78 : Tr := Tr.leaf [4,12,6,3] 0 [7,1,9,10,5,0] 1
def a79 : Tr := Tr.leaf [4,8,2,3] 0 [7,1,9,10,5,0] 1
def a80 : Tr := Tr.leaf [4,9,3] 0 [7,1,2,11,6,0] 1
def a81 : Tr := Tr.leaf [4,10,2,11] 0 [7,1,9,3,5,0] 1
def a82 : Tr := Tr.leaf [4,11,3] 0 [7,1,9,10,5,0] 1
def a83 : Tr := Tr.leaf [4,13,1,9,3] 0 [7,8,2,11,6,0] 0
def a84 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11] 0
def a85 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11] 1
def a86 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,11,9] 2
def a87 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,10] 2
def a88 : Tr := Tr.leaf [4,5,6,13,1,9,3] 0 [7,8,2,11,12,0] 0
def a89 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,11,12] 1
def a90 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12] 2
def a91 : Tr := Tr.leaf [4,12,3] 0 [7,1,9,10,5,0] 1
def a92 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12] 0
def a93 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12] 1
def a94 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,2,11,12,9] 2
def a95 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,10] 2
def a96 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12] 3
def a97 : Tr := Tr.leaf [4,5,6,1,9,3] 0 [7,8,2,11,12,13,0] 0
def a98 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6] 2
def a99 : Tr := Tr.leaf [4,5,6,3] 0 [7,1,2,11,12,13,0] 1
def a100 : Tr := Tr.leaf [4,5,6] 0 [7,1,2,11,12,13,0] 1
def a101 : Tr := Tr.leaf [4,5,6] 1 [7,1,2,11,12,13,0] 1
def a102 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6] 0
def a103 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6] 1
def a104 : Tr := Tr.leaf [4,5,6,9,3] 0 [7,1,2,11,12,13,0] 1
def a105 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6,10] 2
def a106 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6] 3
def a107 : Tr := Tr.leaf [4,5,0,1,9,3] 0 [7,8,2,11,12,6] 4
def a108 : Tr := Tr.leaf [4,5,1,9,3] 0 [7,8,2,11,13,0] 0
def a109 : Tr := Tr.leaf [4,12,6,0,1,9,3] 0 [7,8,2,11,13,5] 2
def a110 : Tr := Tr.leaf [4,5,3] 0 [7,1,2,11,13,0] 1
def a111 : Tr := Tr.leaf [4,5] 0 [7,1,2,11,13,0] 1
def a112 : Tr := Tr.leaf [4,12,6,0,1,9,3] 0 [7,8,2,11,13,5] 0
def a113 : Tr := Tr.leaf [4,12,6,0,1,9,3] 0 [7,8,2,11,13,5] 1
def a114 : Tr := Tr.leaf [4,5,9,3] 0 [7,1,2,11,13,0] 1
def a115 : Tr := Tr.leaf [4,5,10,3] 0 [7,1,2,11,13,0] 1
def a116 : Tr := Tr.leaf [4,12,6,0,1,9,3] 0 [7,8,2,11,13,5] 3
def a117 : Tr := Tr.leaf [4,5,12] 1 [7,1,2,11,13,0] 1
def a118 : Tr := Tr.leaf [4,12,6,0,1,9,3] 0 [7,8,2,11,13,5] 4
def a119 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,10] 0
def a120 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,10,8] 1
def a121 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,10] 2
def a122 : Tr := Tr.leaf [4,12,6,13,1,9] 0 [7,8,2,3,5,0] 0
def a123 : Tr := Tr.leaf [4,5,6,13,1,9] 1 [7,8,2,11,0] 0
def a124 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11] 2
def a125 : Tr := Tr.leaf [4,12,6,13,1,9,10,3] 0 [7,8,2,11,5,0] 0
def a126 : Tr := Tr.leaf [4,0,1,9,10,3] 0 [7,8,2,11,6,13,5] 4
def a127 : Tr := Tr.leaf [4,1,9,10,3] 0 [7,8,2,11,6,0] 0
def a128 : Tr := Tr.leaf [4,2,3] 0 [7,1,9,5,0] 1
def a129 : Tr := Tr.leaf [4,12,0,1,9,10,3] 0 [7,8,2,11,6,13,5] 4
def a130 : Tr := Tr.leaf [4,12,1,9,10,3] 0 [7,8,2,11,6,0] 0
def a131 : Tr := Tr.leaf [4,12,2,3] 0 [7,1,9,5,0] 1
def a132 : Tr := Tr.leaf [4,5,6,13,1,9] 1 [7,8,2,3,0] 0
def a133 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3] 2
def a134 : Tr := Tr.leaf [4,5,1,9] 1 [7,8,2,3,6,0] 0
def a135 : Tr := Tr.leaf [4,5,2,11] 0 [7,1,9,10,3,6,0] 1
def a136 : Tr := Tr.leaf [4,5,0,2,11] 0 [7,1,9,10,3,6,13] 1
def a137 : Tr := Tr.leaf [4,5,0,8,2,11] 0 [7,1,9,10,3,6,13] 1
def a138 : Tr := Tr.leaf [4,5,0,9] 1 [7,1,2,3,6,13] 1
def a139 : Tr := Tr.leaf [4,5,0,10,3] 0 [7,1,2,11,6,13] 1
def a140 : Tr := Tr.leaf [4,5,8,2,11] 0 [7,1,9,10,3,6,0] 1
def a141 : Tr := Tr.leaf [4,5,9] 1 [7,1,2,3,6,0] 1
def a142 : Tr := Tr.leaf [4,5,10,3] 0 [7,1,2,11,6,0] 1
def a143 : Tr := Tr.leaf [4,5,13,1,9] 1 [7,8,2,3,6,0] 0
def a144 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3] 0
def a145 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3] 1
def a146 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3,10] 2
def a147 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3,11] 3
def a148 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,3,12] 0
def a149 : Tr := Tr.leaf [4,5,6,1,9] 1 [7,8,2,3,13,0] 0
def a150 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6] 2
def a151 : Tr := Tr.leaf [4,6,3] 0 [7,1,9,5,0] 1
def a152 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6] 0
def a153 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6] 1
def a154 : Tr := Tr.leaf [4,5,6,9] 1 [7,1,2,3,13,0] 1
def a155 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6,10] 2
def a156 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6] 3
def a157 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,6,12] 4
def a158 : Tr := Tr.leaf [4,12,8,2,3] 0 [7,1,9,5,0] 1
def a159 : Tr := Tr.leaf [4,12,9,10,3] 0 [7,1,2,11,6,0] 1
def a160 : Tr := Tr.leaf [4,12,10,2,3] 0 [7,1,9,5,0] 1
def a161 : Tr := Tr.leaf [4,12,11,3] 0 [7,1,9,5,0] 1
def a162 : Tr := Tr.leaf [4,12,13,1,9,10,3] 0 [7,8,2,11,6,0] 0
def a163 : Tr := Tr.leaf [4,12,6,3] 0 [7,1,9,5,0] 1
def a164 : Tr := Tr.leaf [4,8,2,3] 0 [7,1,9,5,0] 1
def a165 : Tr := Tr.leaf [4,9,10,3] 0 [7,1,2,11,6,0] 1
def a166 : Tr := Tr.leaf [4,10,2,3] 0 [7,1,9,5,0] 1
def a167 : Tr := Tr.leaf [4,11,3] 0 [7,1,9,5,0] 1
def a168 : Tr := Tr.leaf [4,13,1,9,10,3] 0 [7,8,2,11,6,0] 0
def a169 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11] 0
def a170 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11] 1
def a171 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,10] 2
def a172 : Tr := Tr.leaf [4,5,6,13,1,9] 1 [7,8,2,11,12,0] 0
def a173 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12] 2
def a174 : Tr := Tr.leaf [4,12,3] 0 [7,1,9,5,0] 1
def a175 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12] 0
def a176 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12] 1
def a177 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,10] 2
def a178 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12] 3
def a179 : Tr := Tr.leaf [4,5,6,1,9] 1 [7,8,2,11,12,13,0] 0
def a180 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6] 2
def a181 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6] 0
def a182 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6] 1
def a183 : Tr := Tr.leaf [4,5,6,9] 1 [7,1,2,11,12,13,0] 1
def a184 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6,10] 2
def a185 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6] 3
def a186 : Tr := Tr.leaf [4,5,0,1,9] 1 [7,8,2,11,12,6] 4
def a187 : Tr := Tr.leaf [4,5,1,9] 1 [7,8,2,11,13,0] 0
def a188 : Tr := Tr.leaf [4,12,6,0,1,9,10,3] 0 [7,8,2,11,13,5] 2
def a189 : Tr := Tr.leaf [4,12,6,0,1,9,10,3] 0 [7,8,2,11,13,5] 0
def a190 : Tr := Tr.leaf [4,12,6,0,1,9,10,3] 0 [7,8,2,11,13,5] 1
def a191 : Tr := Tr.leaf [4,5,9] 1 [7,1,2,11,13,0] 1
def a192 : Tr := Tr.leaf [4,12,6,0,1,9,10,3] 0 [7,8,2,11,13,5] 3
def a193 : Tr := Tr.leaf [4,12,6,0,1,9,10,3] 0 [7,8,2,11,13,5] 4
def a194 : Tr := Tr.leaf [4,12,6,13,1,9] 2 [7,8,2,3,5,0] 0
def a195 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9] 0
def a196 : Tr := Tr.leaf [4,5,6,13] 1 [7,1,9,8] 1
def a197 : Tr := Tr.leaf [4,12,6,13,1,9,11] 0 [7,8,2,3,5,0] 0
def a198 : Tr := Tr.leaf [4,12,6,13,1,9] 1 [7,8,2,3,5,0] 0
def a199 : Tr := Tr.leaf [4,12,6,13,1,9] 3 [7,8,2,3,5,0] 0
def a200 : Tr := Tr.leaf [4,12,6,13] 2 [7,1,2,3,5,0] 1
def a201 : Tr := Tr.leaf [4,5,6,13,1,2,3] 0 [7,8,0] 0
def a202 : Tr := Tr.leaf [4,12,6,13,1,2,11] 0 [7,8,3,5,0] 0
def a203 : Tr := Tr.leaf [4,5,6,13,1,9,10,3] 0 [7,8,2,11,0] 0
def a204 : Tr := Tr.leaf [4,12,6,0,2,11] 0 [7,1,9,10,3,5] 1
def a205 : Tr := Tr.leaf [4,5,2,3] 0 [7,1,9,10,0] 1
def a206 : Tr := Tr.leaf [4,5,3] 0 [7,1,2,11] 1
def a207 : Tr := Tr.leaf [4,5] 0 [7,1,2,11] 1
def a208 : Tr := Tr.leaf [4,12,6,0,1,9,10] 3 [7,8,2,3,5] 0
def a209 : Tr := Tr.leaf [4,5,8,2,3] 0 [7,1,9,10,0] 1
def a210 : Tr := Tr.leaf [4,5,9,10,3] 0 [7,1,2,11] 1
def a211 : Tr := Tr.leaf [4,5,10,3] 0 [7,1,2,11] 1
def a212 : Tr := Tr.leaf [4,5,11,3] 0 [7,1,9,10,0] 1
def a213 : Tr := Tr.leaf [4,5,12] 1 [7,1,2,11] 1
def a214 : Tr := Tr.leaf [4,12,6,0,1,9,10] 3 [7,8,2,3,5,13] 0
def a215 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10] 1
def a216 : Tr := Tr.leaf [4,12,6,13,1,9,10] 0 [7,8,2,3,5,0] 2
def a217 : Tr := Tr.leaf [4,5,6,13,1,9,10] 1 [7,8,2,3,0] 2
def a218 : Tr := Tr.leaf [4,5,0,2,11] 0 [7,1,9,10,3] 1
def a219 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3,6,13] 0
def a220 : Tr := Tr.leaf [4,5,0,2,11] 0 [7,1,9,10,3] 2
def a221 : Tr := Tr.leaf [4,5,0,2,11] 0 [7,1,9,10,3] 3
def a222 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3,12,6,13] 0
def a223 : Tr := Tr.leaf [4,5,0,1,9,10] 1 [7,8,2,3,13] 0
def a224 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10,6,13] 1
def a225 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10] 0
def a226 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10,8] 1
def a227 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10] 2
def a228 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10,11] 1
def a229 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10,12,6,13] 1
def a230 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,10,13] 1
def a231 : Tr := Tr.leaf [4,5,0,3] 0 [7,1,2,11] 1
def a232 : Tr := Tr.leaf [4,5,0] 0 [7,1,2,11] 1
def a233 : Tr := Tr.leaf [4,5,0] 1 [7,1,2,11] 1
def a234 : Tr := Tr.leaf [4,5,0,6] 2 [7,1,2,11] 1
def a235 : Tr := Tr.leaf [4,5,0,8] 0 [7,1,2,11] 1
def a236 : Tr := Tr.leaf [4,5,0,9,10,3] 0 [7,1,2,11] 1
def a237 : Tr := Tr.leaf [4,5,0,10,3] 0 [7,1,2,11] 1
def a238 : Tr := Tr.leaf [4,12,6,0,11] 0 [7,1,2,3,5] 1
def a239 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10] 1
def a240 : Tr := Tr.leaf [4,5,0,11] 0 [7,1,2,3] 1
def a241 : Tr := Tr.leaf [4,5,0,11] 0 [7,1,2,3,9] 2
def a242 : Tr := Tr.leaf [4,5,0,11] 0 [7,1,2,3,10] 2
def a243 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10,6,13] 1
def a244 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10] 0
def a245 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10,8] 1
def a246 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10] 2
def a247 : Tr := Tr.leaf [4,12,6,13,1,9,10,11] 4 [7,8,2,3,5,0] 0
def a248 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10,12,6,13] 1
def a249 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,10,13] 1
def a250 : Tr := Tr.leaf [4,5,0,12] 1 [7,1,2,11] 1
def a251 : Tr := Tr.leaf [4,5,0,13] 2 [7,1,2,11] 1
def a252 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11] 2
def a253 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11,6,13] 0
def a254 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11] 0
def a255 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11] 1
def a256 : Tr := Tr.leaf [4,5,0,1] 2 [7,8,2,11,9] 2
def a257 : Tr := Tr.leaf [4,5,0,1,3] 0 [7,8,2,11,9] 2
def a258 : Tr := Tr.leaf [4,5,0,1] 0 [7,8,2,11,9] 2
def a259 : Tr := Tr.leaf [4,5,0,1] 1 [7,8,2,11,9] 2
def a260 : Tr := Tr.leaf [4,5,0,1,6] 2 [7,8,2,11,9] 2
def a261 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1] 0
def a262 : Tr := Tr.leaf [4,5,0,3] 0 [7,1,2,11,9] 2
def a263 : Tr := Tr.leaf [4,5,0] 0 [7,1,2,11,9] 2
def a264 : Tr := Tr.leaf [4,5,0] 1 [7,1,2,11,9] 2
def a265 : Tr := Tr.leaf [4,5,0,6] 2 [7,1,2,11,9] 2
def a266 : Tr := Tr.leaf [4,5,0,8,2,3] 0 [7,1] 0
def a267 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1] 0
def a268 : Tr := Tr.leaf [4,5,0,10,2,3] 0 [7,1] 0
def a269 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1] 0
def a270 : Tr := Tr.leaf [4,5,0,12] 1 [7,1,2,11,9] 2
def a271 : Tr := Tr.leaf [4,5,0,13] 2 [7,1,2,11,9] 2
def a272 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,8] 1
def a273 : Tr := Tr.leaf [4,5,0,8] 0 [7,1,2,11,9] 2
def a274 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,8] 1
def a275 : Tr := Tr.leaf [4,5,0,10,2,3] 0 [7,1,8] 1
def a276 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,8] 1
def a277 : Tr := Tr.leaf [4,5,0,1,10,3] 0 [7,8,2,11,9] 2
def a278 : Tr := Tr.leaf [4,12,6,13,1,11] 0 [7,8,2,3,5,0] 0
def a279 : Tr := Tr.leaf [4,5,0,1,12] 1 [7,8,2,11,9] 2
def a280 : Tr := Tr.leaf [4,5,0,1,13] 2 [7,8,2,11,9] 2
def a281 : Tr := Tr.leaf [4,5,0,1,9] 2 [7,8,2,11,10] 2
def a282 : Tr := Tr.leaf [4,5,0,1,9] 3 [7,8,2,11,10] 2
def a283 : Tr := Tr.leaf [4,5,0,1,9] 0 [7,8,2,11,10] 2
def a284 : Tr := Tr.leaf [4,5,0,1,9,6] 2 [7,8,2,11,10] 2
def a285 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9] 0
def a286 : Tr := Tr.leaf [4,5,0,3] 0 [7,1,2,11,10] 2
def a287 : Tr := Tr.leaf [4,5,0] 0 [7,1,2,11,10] 2
def a288 : Tr := Tr.leaf [4,5,0] 1 [7,1,2,11,10] 2
def a289 : Tr := Tr.leaf [4,5,0,6] 2 [7,1,2,11,10] 2
def a290 : Tr := Tr.leaf [4,5,0,8,2,3] 0 [7,1,9] 0
def a291 : Tr := Tr.leaf [4,5,0,1] 2 [7,8,2,11,10] 2
def a292 : Tr := Tr.leaf [4,5,0,1,3] 0 [7,8,2,11,10] 2
def a293 : Tr := Tr.leaf [4,5,0,1] 0 [7,8,2,11,10] 2
def a294 : Tr := Tr.leaf [4,5,0,1] 1 [7,8,2,11,10] 2
def a295 : Tr := Tr.leaf [4,5,0,1,6] 2 [7,8,2,11,10] 2
def a296 : Tr := Tr.leaf [4,12,6,0,9,2,11] 0 [7,1,10,3,5] 1
def a297 : Tr := Tr.leaf [4,5,2,3] 0 [7,1,9] 0
def a298 : Tr := Tr.leaf [4,5,3] 0 [7,1,2,11,10,0] 1
def a299 : Tr := Tr.leaf [4,5] 0 [7,1,2,11,10,0] 1
def a300 : Tr := Tr.leaf [4,5,8,2,3] 0 [7,1,9] 0
def a301 : Tr := Tr.leaf [4,5,9,2,3] 0 [7,1,10,0] 1
def a302 : Tr := Tr.leaf [4,5,10,2,3] 0 [7,1,9] 0
def a303 : Tr := Tr.leaf [4,5,11,3] 0 [7,1,9] 0
def a304 : Tr := Tr.leaf [4,5,12] 1 [7,1,2,11,10,0] 1
def a305 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10] 1
def a306 : Tr := Tr.leaf [4,5,0,9,2,11] 0 [7,1,10,3] 1
def a307 : Tr := Tr.leaf [4,5,0,1,10] 1 [7,8,2,3,9] 2
def a308 : Tr := Tr.leaf [4,5,0,9,2,11] 0 [7,1,10,3] 2
def a309 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10,6,13] 1
def a310 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10] 0
def a311 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10,8] 1
def a312 : Tr := Tr.leaf [4,12,6,13,1,9,10] 5 [7,8,2,3,5,0] 0
def a313 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10,11] 2
def a314 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10,12,6,13] 1
def a315 : Tr := Tr.leaf [4,5,0,9,2,3] 0 [7,1,10,13] 1
def a316 : Tr := Tr.leaf [4,5,0,1,12] 1 [7,8,2,11,10] 2
def a317 : Tr := Tr.leaf [4,5,0,1,13] 2 [7,8,2,11,10] 2
def a318 : Tr := Tr.leaf [4,5,0,10,2,3] 0 [7,1,9] 0
def a319 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9] 0
def a320 : Tr := Tr.leaf [4,5,0,12] 1 [7,1,2,11,10] 2
def a321 : Tr := Tr.leaf [4,5,0,13] 2 [7,1,2,11,10] 2
def a322 : Tr := Tr.leaf [4,5,0,2,3] 0 [7,1,9,8] 1
def a323 : Tr := Tr.leaf [4,5,0,8] 0 [7,1,2,11,10] 2
def a324 : Tr := Tr.leaf [4,5,0,9,8] 0 [7,1,2,11,10] 2
def a325 : Tr := Tr.leaf [4,5,0,10,2,3] 0 [7,1,9,8] 1
def a326 : Tr := Tr.leaf [4,5,0,11,3] 0 [7,1,9,8] 1
def a327 : Tr := Tr.leaf [4,5,0,1,9,12] 1 [7,8,2,11,10] 2
def a328 : Tr := Tr.leaf [4,5,0,1,9,13] 2 [7,8,2,11,10] 2
def a329 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11,12,6,13] 0
def a330 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,11,13] 0
def a331 : Tr := Tr.leaf [4,12,6,13,1,2,3] 0 [7,8,5,0] 0
def a332 : Tr := Tr.leaf [4,5,0,1,2,3] 0 [7,8,6,13] 0
def a333 : Tr := Tr.leaf [4,5,0,1,2,3] 0 [7,8] 0
def a334 : Tr := Tr.leaf [4,12,6,13,1,2,11] 0 [7,8,9,10,3,5,0] 0
def a335 : Tr := Tr.leaf [4,12,6,13,1,2,11] 0 [7,8,10,3,5,0] 0
def a336 : Tr := Tr.leaf [4,5,6,13,1,9,10,3] 0 [7,8,2,0] 0
def a337 : Tr := Tr.leaf [4,12,6,13,1,2] 4 [7,8,11,3,5,0] 0
def a338 : Tr := Tr.leaf [4,12,6,13,1,2] 0 [7,8,11,3,5,0] 0
def a339 : Tr := Tr.leaf [4,12,6,13,1,9,10,3] 0 [7,8,2,5,0] 0
def a340 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,6,13] 0
def a341 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2] 0
def a342 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2] 1
def a343 : Tr := Tr.leaf [4,12,6,13,1,2,9] 5 [7,8,11,3,5,0] 0
def a344 : Tr := Tr.leaf [4,12,6,13,1,2,10] 5 [7,8,11,3,5,0] 0
def a345 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,12,6,13] 0
def a346 : Tr := Tr.leaf [4,5,0,1,9,10,3] 0 [7,8,2,13] 0
def a347 : Tr := Tr.leaf [4,5,0,1,2,3] 0 [7,8,12,6,13] 0
def a348 : Tr := Tr.leaf [4,5,0,1,2,3] 0 [7,8,13] 0
def a349 : Tr := Tr.leaf [4,12,6,13,8,2,11] 0 [7,1,9,10,3,5,0] 1
def a350 : Tr := Tr.leaf [4,5,6,13,9,2,3] 0 [7,1,0] 1
def a351 : Tr := Tr.leaf [4,12,6,13,9,2,11] 0 [7,1,3,5,0] 1
def a352 : Tr := Tr.leaf [4,12,6,13,1] 0 [7,8,2,3,5,0] 0
def a353 : Tr := Tr.leaf [4,12,6,13,9,2,3] 0 [7,1,5,0] 1
def a354 : Tr := Tr.leaf [4,12,6,13,1] 2 [7,8,2,3,5,0] 0
def a355 : Tr := Tr.leaf [4,5,6,13,9,2,3] 0 [7,1] 0
def a356 : Tr := Tr.leaf [4,5,6,13,9,2,3] 0 [7,1,8] 1
def a357 : Tr := Tr.leaf [4,12,6,13,9,2,11] 0 [7,1,10,3,5,0] 1
def a358 : Tr := Tr.leaf [4,12,6,13,1] 1 [7,8,2,3,5,0] 0
def a359 : Tr := Tr.leaf [4,12,6,13,1] 3 [7,8,2,3,5,0] 0
def a360 : Tr := Tr.leaf [4,5,6,13,10,2,3] 0 [7,1,9,0] 1
def a361 : Tr := Tr.leaf [4,5,6,13,10,2,3] 0 [7,1,9] 1
def a362 : Tr := Tr.leaf [4,12,6,13,10,2,11] 0 [7,1,9,3,5,0] 1
def a363 : Tr := Tr.leaf [4,12,6,13,10,2,3] 0 [7,1,9,5,0] 1
def a364 : Tr := Tr.leaf [4,5,6,13,10,2,3] 0 [7,1,9] 0
def a365 : Tr := Tr.leaf [4,5,6,13,10,2,3] 0 [7,1,9,8] 1
def a366 : Tr := Tr.leaf [4,12,6,13,11] 0 [7,1,2,3,5,0] 1
def a367 : Tr := Tr.leaf [4,12,6,13] 1 [7,1,2,3,5,0] 1

def T1 : Tr :=
(B 4 0 a21
(B 4 1 a22
(B 4 2 a23
(B 4 3 a24
(B 4 6 (B 12 0 a25
(B 12 1 a26
(B 12 2 a27
(B 12 3 a28
(B 12 4 a29
(B 12 7 (B 3 0 a30
(B 3 1 a31
(B 3 2 a32
(B 3 6 (B 5 1 a33
(B 5 2 a34
(B 5 3 a35
(B 5 4 a36
(B 5 7 (B 0 2 a37
(B 0 3 a38
(B 0 4 a39
(B 0 5 a40
(B 0 6 a41
(B 0 8 a42
(B 0 9 a43
(B 0 10 a44
(B 0 11 a45
(B 0 12 a46
(B 0 13 a47
(X 0))))))))))))
(B 5 8 a48
(B 5 9 a49
(B 5 10 a50
(B 5 11 a51
(B 5 12 a52
(B 5 13 a53
(X 5))))))))))))
(B 3 7 a54
(B 3 8 a55
(B 3 9 a56
(B 3 10 a57
(B 3 11 a58
(B 3 12 a59
(B 3 13 (B 6 1 a60
(B 6 2 a61
(B 6 3 a62
(B 6 4 a63
(B 6 5 a64
(B 6 7 a65
(B 6 8 a66
(B 6 9 a67
(B 6 10 a68
(B 6 11 a69
(B 6 12 a70
(X 6))))))))))))
(X 3))))))))))))
(B 12 8 a71
(B 12 9 a72
(B 12 10 a73
(B 12 11 a74
(B 12 13 a75
(X 12))))))))))))
(B 4 7 (B 12 0 a25
(B 12 1 a26
(B 12 2 a27
(B 12 3 a28
(B 12 4 a29
(B 12 7 (B 3 0 a30
(B 3 1 a31
(B 3 2 a32
(B 3 6 (B 5 1 a33
(B 5 2 a34
(B 5 3 a35
(B 5 4 a36
(B 5 7 (B 0 2 a37
(B 0 3 a38
(B 0 4 a39
(B 0 5 a40
(B 0 6 a76
(B 0 8 a42
(B 0 9 a43
(B 0 10 a44
(B 0 11 a45
(B 0 12 a46
(B 0 13 a77
(X 0))))))))))))
(B 5 8 a48
(B 5 9 a49
(B 5 10 a50
(B 5 11 a51
(B 5 12 a52
(B 5 13 a53
(X 5))))))))))))
(B 3 7 a54
(B 3 8 a55
(B 3 9 a56
(B 3 10 a57
(B 3 11 a58
(B 3 12 a59
(B 3 13 (B 6 1 a60
(B 6 2 a61
(B 6 3 a78
(B 6 4 a63
(B 6 5 a64
(B 6 7 a65
(B 6 8 a66
(B 6 9 a67
(B 6 10 a68
(B 6 11 a69
(B 6 12 a70
(X 6))))))))))))
(X 3))))))))))))
(B 12 8 a71
(B 12 9 a72
(B 12 10 a73
(B 12 11 a74
(B 12 13 a75
(X 12))))))))))))
(B 4 8 a79
(B 4 9 a80
(B 4 10 a81
(B 4 11 a82
(B 4 13 a83
(X 4))))))))))))

def T2 : Tr :=
(B 4 0 a126
(B 4 1 a127
(B 4 2 a128
(B 4 3 a24
(B 4 6 (B 12 0 a129
(B 12 1 a130
(B 12 2 a131
(B 12 3 a28
(B 12 4 a29
(B 12 7 (B 3 0 a132
(B 3 1 a31
(B 3 2 a133
(B 3 6 (B 5 1 a134
(B 5 2 a135
(B 5 3 a35
(B 5 4 a36
(B 5 7 (B 0 2 a136
(B 0 3 a38
(B 0 4 a39
(B 0 5 a40
(B 0 6 a41
(B 0 8 a137
(B 0 9 a138
(B 0 10 a139
(B 0 11 a45
(B 0 12 a46
(B 0 13 a47
(X 0))))))))))))
(B 5 8 a140
(B 5 9 a141
(B 5 10 a142
(B 5 11 a51
(B 5 12 a52
(B 5 13 a143
(X 5))))))))))))
(B 3 7 a144
(B 3 8 a145
(B 3 9 a56
(B 3 10 a146
(B 3 11 a147
(B 3 12 a148
(B 3 13 (B 6 1 a149
(B 6 2 a150
(B 6 3 a151
(B 6 4 a63
(B 6 5 a64
(B 6 7 a152
(B 6 8 a153
(B 6 9 a154
(B 6 10 a155
(B 6 11 a156
(B 6 12 a157
(X 6))))))))))))
(X 3))))))))))))
(B 12 8 a158
(B 12 9 a159
(B 12 10 a160
(B 12 11 a161
(B 12 13 a162
(X 12))))))))))))
(B 4 7 (B 12 0 a129
(B 12 1 a130
(B 12 2 a131
(B 12 3 a28
(B 12 4 a29
(B 12 7 (B 3 0 a132
(B 3 1 a31
(B 3 2 a133
(B 3 6 (B 5 1 a134
(B 5 2 a135
(B 5 3 a35
(B 5 4 a36
(B 5 7 (B 0 2 a136
(B 0 3 a38
(B 0 4 a39
(B 0 5 a40
(B 0 6 a76
(B 0 8 a137
(B 0 9 a138
(B 0 10 a139
(B 0 11 a45
(B 0 12 a46
(B 0 13 a77
(X 0))))))))))))
(B 5 8 a140
(B 5 9 a141
(B 5 10 a142
(B 5 11 a51
(B 5 12 a52
(B 5 13 a143
(X 5))))))))))))
(B 3 7 a144
(B 3 8 a145
(B 3 9 a56
(B 3 10 a146
(B 3 11 a147
(B 3 12 a148
(B 3 13 (B 6 1 a149
(B 6 2 a150
(B 6 3 a163
(B 6 4 a63
(B 6 5 a64
(B 6 7 a152
(B 6 8 a153
(B 6 9 a154
(B 6 10 a155
(B 6 11 a156
(B 6 12 a157
(X 6))))))))))))
(X 3))))))))))))
(B 12 8 a158
(B 12 9 a159
(B 12 10 a160
(B 12 11 a161
(B 12 13 a162
(X 12))))))))))))
(B 4 8 a164
(B 4 9 a165
(B 4 10 a166
(B 4 11 a167
(B 4 13 a168
(X 4))))))))))))

def T3 : Tr :=
(B 9 0 a13
(B 9 1 a14
(B 9 3 (B 10 0 a15
(B 10 1 a16
(B 10 4 a3
(B 10 5 (B 11 0 a17
(B 11 1 a18
(B 11 2 a19
(B 11 5 a20
(B 11 6 T1
(B 11 7 a84
(B 11 8 a85
(B 11 9 a86
(B 11 10 a87
(B 11 12 (B 12 0 a88
(B 12 1 a89
(B 12 2 a90
(B 12 3 a91
(B 12 4 a29
(B 12 7 a92
(B 12 8 a93
(B 12 9 a94
(B 12 10 a95
(B 12 11 a96
(B 12 13 (B 6 1 a97
(B 6 2 a98
(B 6 3 a99
(B 6 4 a100
(B 6 5 a101
(B 6 7 a102
(B 6 8 a103
(B 6 9 a104
(B 6 10 a105
(B 6 11 a106
(B 6 12 a107
(X 6))))))))))))
(X 12))))))))))))
(B 11 13 (B 5 1 a108
(B 5 2 a109
(B 5 3 a110
(B 5 4 a111
(B 5 7 a112
(B 5 8 a113
(B 5 9 a114
(B 5 10 a115
(B 5 11 a116
(B 5 12 a117
(B 5 13 a118
(X 5))))))))))))
(X 11))))))))))))
(B 10 6 a5
(B 10 7 a119
(B 10 8 a120
(B 10 9 a121
(B 10 11 a9
(B 10 12 a10
(B 10 13 a11
(X 10))))))))))))
(B 9 4 a122
(B 9 5 (B 10 0 a15
(B 10 1 a16
(B 10 4 a3
(B 10 5 (B 11 0 a123
(B 11 1 a18
(B 11 2 a124
(B 11 5 a125
(B 11 6 T2
(B 11 7 a169
(B 11 8 a170
(B 11 9 a86
(B 11 10 a171
(B 11 12 (B 12 0 a172
(B 12 1 a89
(B 12 2 a173
(B 12 3 a174
(B 12 4 a29
(B 12 7 a175
(B 12 8 a176
(B 12 9 a94
(B 12 10 a177
(B 12 11 a178
(B 12 13 (B 6 1 a179
(B 6 2 a180
(B 6 3 a99
(B 6 4 a100
(B 6 5 a101
(B 6 7 a181
(B 6 8 a182
(B 6 9 a183
(B 6 10 a184
(B 6 11 a185
(B 6 12 a186
(X 6))))))))))))
(X 12))))))))))))
(B 11 13 (B 5 1 a187
(B 5 2 a188
(B 5 3 a110
(B 5 4 a111
(B 5 7 a189
(B 5 8 a190
(B 5 9 a191
(B 5 10 a115
(B 5 11 a192
(B 5 12 a117
(B 5 13 a193
(X 5))))))))))))
(X 11))))))))))))
(B 10 6 a5
(B 10 7 a119
(B 10 8 a120
(B 10 9 a121
(B 10 11 a9
(B 10 12 a10
(B 10 13 a11
(X 10))))))))))))
(B 9 6 a194
(B 9 7 a195
(B 9 8 a196
(B 9 11 a197
(B 9 12 a198
(B 9 13 a199
(X 9))))))))))))

def T4 : Tr :=
(B 0 2 (B 10 0 (B 5 1 a204
(B 5 2 a205
(B 5 3 a206
(B 5 4 a207
(B 5 7 a208
(B 5 8 a209
(B 5 9 a210
(B 5 10 a211
(B 5 11 a212
(B 5 12 a213
(B 5 13 a214
(X 5))))))))))))
(B 10 1 a215
(B 10 4 a216
(B 10 5 (B 3 0 a217
(B 3 1 a218
(B 3 2 a32
(B 3 6 a219
(B 3 7 a54
(B 3 8 a55
(B 3 9 a220
(B 3 10 a221
(B 3 11 a58
(B 3 12 a222
(B 3 13 a223
(X 3))))))))))))
(B 10 6 a224
(B 10 7 a225
(B 10 8 a226
(B 10 9 a227
(B 10 11 a228
(B 10 12 a229
(B 10 13 a230
(X 10))))))))))))
(B 0 3 a231
(B 0 4 a232
(B 0 5 a233
(B 0 6 a234
(B 0 8 a235
(B 0 9 a236
(B 0 10 a237
(B 0 11 (B 10 0 (B 5 1 a238
(B 5 2 a205
(B 5 3 a206
(B 5 4 a207
(B 5 7 a208
(B 5 8 a209
(B 5 9 a210
(B 5 10 a211
(B 5 11 a212
(B 5 12 a213
(B 5 13 a214
(X 5))))))))))))
(B 10 1 a239
(B 10 4 a3
(B 10 5 (B 3 0 a30
(B 3 1 a240
(B 3 2 a32
(B 3 6 a219
(B 3 7 a54
(B 3 8 a55
(B 3 9 a241
(B 3 10 a242
(B 3 11 a58
(B 3 12 a222
(B 3 13 a223
(X 3))))))))))))
(B 10 6 a243
(B 10 7 a244
(B 10 8 a245
(B 10 9 a246
(B 10 11 a247
(B 10 12 a248
(B 10 13 a249
(X 10))))))))))))
(B 0 12 a250
(B 0 13 a251
(X 0))))))))))))

def T5 : Tr :=
(B 9 0 a281
(B 9 1 a282
(B 9 3 a87
(B 9 4 a283
(B 9 5 a171
(B 9 6 a284
(B 9 7 (B 0 2 a285
(B 0 3 a286
(B 0 4 a287
(B 0 5 a288
(B 0 6 a289
(B 0 8 a290
(B 0 9 (B 1 0 a291
(B 1 3 a292
(B 1 4 a293
(B 1 5 a294
(B 1 6 a295
(B 1 7 a267
(B 1 8 a274
(B 1 10 (B 10 0 (B 5 1 a296
(B 5 2 a297
(B 5 3 a298
(B 5 4 a299
(B 5 7 a208
(B 5 8 a300
(B 5 9 a301
(B 5 10 a302
(B 5 11 a303
(B 5 12 a304
(B 5 13 a214
(X 5))))))))))))
(B 10 1 a305
(B 10 4 a3
(B 10 5 (B 3 0 a30
(B 3 1 a306
(B 3 2 a32
(B 3 6 a219
(B 3 7 a54
(B 3 8 a55
(B 3 9 a307
(B 3 10 a308
(B 3 11 a58
(B 3 12 a222
(B 3 13 a223
(X 3))))))))))))
(B 10 6 a309
(B 10 7 a310
(B 10 8 a311
(B 10 9 a312
(B 10 11 a313
(B 10 12 a314
(B 10 13 a315
(X 10))))))))))))
(B 1 11 a278
(B 1 12 a316
(B 1 13 a317
(X 1))))))))))))
(B 0 10 a318
(B 0 11 a319
(B 0 12 a320
(B 0 13 a321
(X 0))))))))))))
(B 9 8 (B 0 2 a322
(B 0 3 a286
(B 0 4 a287
(B 0 5 a288
(B 0 6 a289
(B 0 8 a323
(B 0 9 a324
(B 0 10 a325
(B 0 11 a326
(B 0 12 a320
(B 0 13 a321
(X 0))))))))))))
(B 9 11 a197
(B 9 12 a327
(B 9 13 a328
(X 9))))))))))))

def T6 : Tr :=
(B 13 2 a0
(B 13 3 (B 10 0 a1
(B 10 1 a2
(B 10 4 a3
(B 10 5 a4
(B 10 6 a5
(B 10 7 a6
(B 10 8 a7
(B 10 9 a8
(B 10 11 a9
(B 10 12 a10
(B 10 13 a11
(X 10))))))))))))
(B 13 4 a12
(B 13 5 T3
(B 13 6 a200
(B 13 7 (B 8 0 a201
(B 8 3 a202
(B 8 4 (B 11 0 a203
(B 11 1 T4
(B 11 2 a252
(B 11 5 a125
(B 11 6 a253
(B 11 7 a254
(B 11 8 a255
(B 11 9 (B 1 0 a256
(B 1 3 a257
(B 1 4 a258
(B 1 5 a259
(B 1 6 a260
(B 1 7 (B 0 2 a261
(B 0 3 a262
(B 0 4 a263
(B 0 5 a264
(B 0 6 a265
(B 0 8 a266
(B 0 9 a267
(B 0 10 a268
(B 0 11 a269
(B 0 12 a270
(B 0 13 a271
(X 0))))))))))))
(B 1 8 (B 0 2 a272
(B 0 3 a262
(B 0 4 a263
(B 0 5 a264
(B 0 6 a265
(B 0 8 a273
(B 0 9 a274
(B 0 10 a275
(B 0 11 a276
(B 0 12 a270
(B 0 13 a271
(X 0))))))))))))
(B 1 10 a277
(B 1 11 a278
(B 1 12 a279
(B 1 13 a280
(X 1))))))))))))
(B 11 10 T5
(B 11 12 a329
(B 11 13 a330
(X 11))))))))))))
(B 8 5 a331
(B 8 6 a332
(B 8 7 a333
(B 8 9 a334
(B 8 10 a335
(B 8 11 (B 2 0 a336
(B 2 1 a337
(B 2 4 a338
(B 2 5 a339
(B 2 6 a340
(B 2 7 a341
(B 2 8 a342
(B 2 9 a343
(B 2 10 a344
(B 2 12 a345
(B 2 13 a346
(X 2))))))))))))
(B 8 12 a347
(B 8 13 a348
(X 8))))))))))))
(B 13 8 a349
(B 13 9 (B 1 0 a350
(B 1 3 a351
(B 1 4 a352
(B 1 5 a353
(B 1 6 a354
(B 1 7 a355
(B 1 8 a356
(B 1 10 a357
(B 1 11 a278
(B 1 12 a358
(B 1 13 a359
(X 1))))))))))))
(B 13 10 (B 9 0 a360
(B 9 1 a361
(B 9 3 a362
(B 9 4 a122
(B 9 5 a363
(B 9 6 a194
(B 9 7 a364
(B 9 8 a365
(B 9 11 a197
(B 9 12 a198
(B 9 13 a199
(X 9))))))))))))
(B 13 11 a366
(B 13 12 a367
(X 13))))))))))))

def T0 : Tr :=
T6

theorem T0_ok : chk N0 14 4 7 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30119_aux

open PEqualNP.Outside.L_lib_30119_aux in
theorem PEqualNP.Outside.L_lib_30119 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 14 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 14 4 7 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
