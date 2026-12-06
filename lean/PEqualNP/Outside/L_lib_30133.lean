import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30133_aux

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

def N0 : List (List ℕ) := [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]

def G0 : List (ℕ × ℕ) := [(0, 1), (0, 4), (1, 3), (1, 4), (2, 8), (2, 9), (3, 4), (3, 5), (4, 5), (4, 10), (5, 6), (5, 7), (6, 7), (6, 11), (7, 2), (7, 12), (8, 0), (8, 1), (8, 9), (9, 0), (9, 1), (10, 5), (10, 6), (11, 2), (11, 7), (12, 0), (12, 2)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [2,8,0,4,10,6,11] 0 [3,5,7,12,1] 0
def a1 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12] 0
def a2 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12] 1
def a3 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12] 2
def a4 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12] 3
def a5 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12] 4
def a6 : Tr := Tr.leaf [2,9,0,4,10,6,11] 0 [3,5,7,12,8,1] 0
def a7 : Tr := Tr.leaf [2,8,0,4,10,6,11] 0 [3,5,7,12,9,1] 0
def a8 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12,10] 2
def a9 : Tr := Tr.leaf [2,8,0,1] 2 [3,4,5,6,7,12,11] 4
def a10 : Tr := Tr.leaf [2,8,1] 0 [3,4,5,6,7,12,0] 1
def a11 : Tr := Tr.leaf [2,8,1,5,6,7] 0 [3,4,10,0] 1
def a12 : Tr := Tr.leaf [2,8,0] 0 [3,4,10,1] 0
def a13 : Tr := Tr.leaf [2,8,1,4,10] 2 [3,5,6,7,12,0] 0
def a14 : Tr := Tr.leaf [2,8,0,5,6,7] 0 [3,4,10,1] 0
def a15 : Tr := Tr.leaf [2,8,0,6,7] 0 [3,4,10,1] 0
def a16 : Tr := Tr.leaf [2,8,0,7] 0 [3,4,10,1] 0
def a17 : Tr := Tr.leaf [2,8,0] 1 [3,4,10,1] 0
def a18 : Tr := Tr.leaf [2,8,0,9] 2 [3,4,10,1] 0
def a19 : Tr := Tr.leaf [2,8,1,5,6,7] 0 [3,4,0] 1
def a20 : Tr := Tr.leaf [2,8,0,10,5,6,7] 0 [3,4,1] 0
def a21 : Tr := Tr.leaf [2,8,1,4] 0 [3,5,6,7,12,0,10] 1
def a22 : Tr := Tr.leaf [2,8,0,1,5,6,7] 0 [3,4] 0
def a23 : Tr := Tr.leaf [2,8,1,4,6,11] 0 [3,5,7,12,0,10] 1
def a24 : Tr := Tr.leaf [2,8,1,5,6,11] 0 [3,4,7,12,0] 1
def a25 : Tr := Tr.leaf [2,8,1,4] 1 [3,5,6,7,12,0,10] 1
def a26 : Tr := Tr.leaf [2,8,0,10,5,6,7] 0 [3,4,9,1] 0
def a27 : Tr := Tr.leaf [2,8,1,4,11] 0 [3,5,6,7,12,0,10] 1
def a28 : Tr := Tr.leaf [2,8,1,5,6,7] 0 [3,4,12,0] 1
def a29 : Tr := Tr.leaf [2,8,0,11] 0 [3,4,10,1] 0
def a30 : Tr := Tr.leaf [2,8,0,12] 2 [3,4,10,1] 0
def a31 : Tr := Tr.leaf [2,8,1,5,7] 0 [3,4,10,6,11,0] 1
def a32 : Tr := Tr.leaf [2,8,0,4,10] 0 [3,5,6,11,1] 0
def a33 : Tr := Tr.leaf [2,8,0,1,4,10] 0 [3,5,6,11] 0
def a34 : Tr := Tr.leaf [2,8,0,1,5,7] 0 [3,4,10,6,11] 1
def a35 : Tr := Tr.leaf [2,8,0,1,4,10] 0 [3,5,6,11] 1
def a36 : Tr := Tr.leaf [2,8,0,1,4,10] 0 [3,5,6,11] 2
def a37 : Tr := Tr.leaf [2,9,0,4,10] 0 [3,5,6,11,8,1] 0
def a38 : Tr := Tr.leaf [2,8,0,4,10] 0 [3,5,6,11,9,1] 0
def a39 : Tr := Tr.leaf [2,8,0,1,5,7] 0 [3,4,10,6,11] 2
def a40 : Tr := Tr.leaf [2,8,1,5,7] 0 [3,4,10,6,11,12,0] 1
def a41 : Tr := Tr.leaf [2,8,0,1,5,6,7] 0 [3,4,10] 0
def a42 : Tr := Tr.leaf [2,8,0,1,5,6,7] 0 [3,4,10] 1
def a43 : Tr := Tr.leaf [2,8,1,5,6,11] 0 [3,4,10,7,12,0] 1
def a44 : Tr := Tr.leaf [2,9,1,5,6,7] 0 [3,4,10,8,0] 1
def a45 : Tr := Tr.leaf [2,8,1,5,6,7] 0 [3,4,10,9,0] 1
def a46 : Tr := Tr.leaf [2,8,1,5,7] 0 [3,4,10,6,0] 1
def a47 : Tr := Tr.leaf [2,8,0,4,10,11] 0 [3,5,6,1] 0
def a48 : Tr := Tr.leaf [2,8,1,5,6] 0 [3,4,10,11,7,12,0] 1
def a49 : Tr := Tr.leaf [2,8,0,1,4,10,11] 0 [3,5,6] 0
def a50 : Tr := Tr.leaf [2,8,0,1,5,7] 0 [3,4,10,6] 1
def a51 : Tr := Tr.leaf [2,8,0,1,4,10,11] 0 [3,5,6] 1
def a52 : Tr := Tr.leaf [2,8,1,5,6] 1 [3,4,10,11,7,12,0] 1
def a53 : Tr := Tr.leaf [2,8,0,4,10,11] 0 [3,5,6,9,1] 0
def a54 : Tr := Tr.leaf [2,8,0,1,5,7] 0 [3,4,10,6] 2
def a55 : Tr := Tr.leaf [2,8,1,5,7] 0 [3,4,10,6,12,0] 1
def a56 : Tr := Tr.leaf [2,8,1,5,6,7] 0 [3,4,10,12,0] 1
def a57 : Tr := Tr.leaf [2,8,1,6,11] 0 [3,4,5,7,12,0] 1
def a58 : Tr := Tr.leaf [2,8,1,7] 0 [3,4,5,6,11,0] 1
def a59 : Tr := Tr.leaf [2,8,9] 0 [3,4,5,6,7,12,0,1] 0
def a60 : Tr := Tr.leaf [2,8,0] 0 [3,4,5,6,11,1] 0
def a61 : Tr := Tr.leaf [2,8,1,4,10,6,11] 2 [3,5,7,12,0] 0
def a62 : Tr := Tr.leaf [2,8,0,5,7] 0 [3,4,10,6,11,1] 0
def a63 : Tr := Tr.leaf [2,8,0,4,10] 2 [3,5,6,11,1] 0
def a64 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,10] 0
def a65 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,10] 1
def a66 : Tr := Tr.leaf [2,8,0,4,10,7] 0 [3,5,6,11,1] 0
def a67 : Tr := Tr.leaf [2,8,0,4,10] 1 [3,5,6,11,1] 0
def a68 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,10,9] 0
def a69 : Tr := Tr.leaf [2,8,0,6,7] 0 [3,4,10,11,1] 0
def a70 : Tr := Tr.leaf [2,8,0,4,10,12] 2 [3,5,6,11,1] 0
def a71 : Tr := Tr.leaf [2,8,0,7] 0 [3,4,5,6,11,1] 0
def a72 : Tr := Tr.leaf [2,8,0] 1 [3,4,5,6,11,1] 0
def a73 : Tr := Tr.leaf [2,8,0,9] 2 [3,4,5,6,11,1] 0
def a74 : Tr := Tr.leaf [2,8,0,4] 2 [3,5,6,11,1] 0
def a75 : Tr := Tr.leaf [2,8,0,4] 0 [3,5,6,11,1] 0
def a76 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4] 0
def a77 : Tr := Tr.leaf [2,8,0,10,5,7] 0 [3,4,6,11,1] 0
def a78 : Tr := Tr.leaf [2,8,0,4,7] 0 [3,5,6,11,1] 0
def a79 : Tr := Tr.leaf [2,8,0,4] 1 [3,5,6,11,1] 0
def a80 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,9] 0
def a81 : Tr := Tr.leaf [2,8,0,10,5,6,7] 0 [3,4,11,1] 0
def a82 : Tr := Tr.leaf [2,8,0,4,12] 2 [3,5,6,11,1] 0
def a83 : Tr := Tr.leaf [2,8,1,7] 0 [3,4,5,6,0] 1
def a84 : Tr := Tr.leaf [2,8,0,11] 0 [3,4,5,6,1] 0
def a85 : Tr := Tr.leaf [2,8,1,4,10,6] 0 [3,5,7,12,0,11] 2
def a86 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6] 0
def a87 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6] 1
def a88 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6] 2
def a89 : Tr := Tr.leaf [2,8,1,4,10,6] 1 [3,5,7,12,0,11] 2
def a90 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,9] 0
def a91 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,10] 2
def a92 : Tr := Tr.leaf [2,8,1,7] 0 [3,4,5,6,12,0] 1
def a93 : Tr := Tr.leaf [2,8,0,12] 2 [3,4,5,6,11,1] 0
def a94 : Tr := Tr.leaf [2,8,9,4,10,6,11] 0 [3,5,7,12,0,1] 0
def a95 : Tr := Tr.leaf [2,8,9,5,7] 0 [3,4,10,6,11,1] 0
def a96 : Tr := Tr.leaf [2,8,9,6,11] 0 [3,4,5,7,12,0,1] 0
def a97 : Tr := Tr.leaf [2,8,9,7] 0 [3,4,5,6,11,1] 0
def a98 : Tr := Tr.leaf [2,8,9] 1 [3,4,5,6,7,12,0,1] 0
def a99 : Tr := Tr.leaf [2,8,9,10,6,11] 0 [3,4,5,7,12,0,1] 0
def a100 : Tr := Tr.leaf [2,8,9,11] 0 [3,4,5,6,7,12,0,1] 0
def a101 : Tr := Tr.leaf [2,8,9,12] 0 [3,4,5,6,11,1] 0
def a102 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,11] 0
def a103 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,11] 1
def a104 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,11] 2
def a105 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,11] 3
def a106 : Tr := Tr.leaf [2,9,1,7] 0 [3,4,5,6,11,8,0] 1
def a107 : Tr := Tr.leaf [2,8,1,7] 0 [3,4,5,6,11,9,0] 1
def a108 : Tr := Tr.leaf [2,8,0,1,7] 0 [3,4,5,6,11,10] 2
def a109 : Tr := Tr.leaf [2,8,1,7] 0 [3,4,5,6,11,12,0] 1
def a110 : Tr := Tr.leaf [2,8,1] 1 [3,4,5,6,7,12,0] 1
def a111 : Tr := Tr.leaf [2,8,1,9] 2 [3,4,5,6,7,12,0] 1
def a112 : Tr := Tr.leaf [2,8,1,10,6,11] 0 [3,4,5,7,12,0] 1
def a113 : Tr := Tr.leaf [2,8,1,11] 0 [3,4,5,6,7,12,0] 1
def a114 : Tr := Tr.leaf [2,8,1,12] 0 [3,4,5,6,7,0] 1
def a115 : Tr := Tr.leaf [2,8,0,4,10,6,11] 0 [3,5,7,1] 0
def a116 : Tr := Tr.leaf [2,8,0,1,4,10,6,11] 0 [3,5,7] 0
def a117 : Tr := Tr.leaf [2,8,0,1,12] 2 [3,4,5,6,7] 1
def a118 : Tr := Tr.leaf [2,8,0,1,4,10,6,11] 0 [3,5,7] 1
def a119 : Tr := Tr.leaf [2,8,0,1,12] 2 [3,4,5,6,7] 3
def a120 : Tr := Tr.leaf [2,9,0,4,10,6,11] 0 [3,5,7,8,1] 0
def a121 : Tr := Tr.leaf [2,8,0,4,10,6,11] 0 [3,5,7,9,1] 0
def a122 : Tr := Tr.leaf [2,8,0,1,12] 2 [3,4,5,6,7,10] 2
def a123 : Tr := Tr.leaf [2,8,0,1,12] 2 [3,4,5,6,7,11] 4

def T1 : Tr :=
(B 1 0 (B 12 1 a0
(B 12 3 a1
(B 12 4 a2
(B 12 5 a3
(B 12 6 a4
(B 12 7 a5
(B 12 8 a6
(B 12 9 a7
(B 12 10 a8
(B 12 11 a9
(X 12)))))))))))
(B 1 2 a10
(B 1 5 (B 10 0 a11
(B 10 1 (B 0 2 a12
(B 0 3 a13
(B 0 5 a14
(B 0 6 a15
(B 0 7 a16
(B 0 8 a17
(B 0 9 a18
(B 0 10 (B 4 0 a19
(B 4 1 a20
(B 4 2 a21
(B 4 3 a22
(B 4 6 a23
(B 4 7 a24
(B 4 8 a25
(B 4 9 a26
(B 4 11 a27
(B 4 12 a28
(X 4)))))))))))
(B 0 11 a29
(B 0 12 a30
(X 0)))))))))))
(B 10 2 (B 11 0 a31
(B 11 1 a32
(B 11 3 a33
(B 11 4 a34
(B 11 5 a35
(B 11 6 a36
(B 11 8 a37
(B 11 9 a38
(B 11 10 a39
(B 11 12 a40
(X 11)))))))))))
(B 10 3 a41
(B 10 4 a42
(B 10 7 a43
(B 10 8 a44
(B 10 9 a45
(B 10 11 (B 6 0 a46
(B 6 1 a47
(B 6 2 a48
(B 6 3 a49
(B 6 4 a50
(B 6 5 a51
(B 6 8 a52
(B 6 9 a53
(B 6 10 a54
(B 6 12 a55
(X 6)))))))))))
(B 10 12 a56
(X 10)))))))))))
(B 1 6 a57
(B 1 7 (B 11 0 a58
(B 11 1 (B 9 2 a59
(B 9 3 (B 0 2 a60
(B 0 3 a61
(B 0 5 a62
(B 0 6 (B 10 0 a63
(B 10 1 a15
(B 10 2 a32
(B 10 3 a64
(B 10 4 a65
(B 10 7 a66
(B 10 8 a67
(B 10 9 a68
(B 10 11 a69
(B 10 12 a70
(X 10)))))))))))
(B 0 7 a71
(B 0 8 a72
(B 0 9 a73
(B 0 10 (B 4 0 a74
(B 4 1 a20
(B 4 2 a75
(B 4 3 a76
(B 4 6 a77
(B 4 7 a78
(B 4 8 a79
(B 4 9 a80
(B 4 11 a81
(B 4 12 a82
(X 4)))))))))))
(B 0 11 (B 6 0 a83
(B 6 1 a84
(B 6 2 a85
(B 6 3 a86
(B 6 4 a87
(B 6 5 a88
(B 6 8 a89
(B 6 9 a90
(B 6 10 a91
(B 6 12 a92
(X 6)))))))))))
(B 0 12 a93
(X 0)))))))))))
(B 9 4 a94
(B 9 5 a95
(B 9 6 a96
(B 9 7 a97
(B 9 8 a98
(B 9 10 a99
(B 9 11 a100
(B 9 12 a101
(X 9)))))))))))
(B 11 3 a102
(B 11 4 a103
(B 11 5 a104
(B 11 6 a105
(B 11 8 a106
(B 11 9 a107
(B 11 10 a108
(B 11 12 a109
(X 11)))))))))))
(B 1 8 a110
(B 1 9 a111
(B 1 10 a112
(B 1 11 a113
(B 1 12 (B 7 0 a114
(B 7 1 a115
(B 7 3 a116
(B 7 4 a117
(B 7 5 a118
(B 7 6 a119
(B 7 8 a120
(B 7 9 a121
(B 7 10 a122
(B 7 11 a123
(X 7)))))))))))
(X 1)))))))))))

def T0 : Tr :=
T1

theorem T0_ok : chk N0 13 2 3 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30133_aux

open PEqualNP.Outside.L_lib_30133_aux in
theorem PEqualNP.Outside.L_lib_30133 : (
  let N : List (List ℕ) := [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 13 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 13 2 3 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
