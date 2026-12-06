import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29164_aux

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

def N0 : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6], [0, 6]]

def G0 : List (ℕ × ℕ) := [(0, 7), (0, 8), (1, 9), (1, 10), (2, 3), (2, 11), (3, 4), (3, 5), (4, 5), (4, 12), (5, 6), (5, 13), (6, 0), (6, 1), (7, 1), (7, 2), (7, 8), (8, 1), (8, 2), (9, 2), (9, 3), (9, 10), (10, 2), (10, 3), (11, 3), (11, 4), (12, 5), (12, 6), (13, 0), (13, 6)]

def B (v w : ℕ) (t1 t2 : Tr) : Tr := .node v w t1 t2

def X (v : ℕ) : Tr := .exh v

def a0 : Tr := Tr.leaf [6,1,9,3,5] 0 [12,0,7,2,11,4] 0
def a1 : Tr := Tr.leaf [6,0,7,8] 1 [12,1,9,2,3,4] 0
def a2 : Tr := Tr.leaf [6,0,7,8,3,5] 0 [12,1,9,2,11,4] 0
def a3 : Tr := Tr.leaf [6,0,7,2,11] 1 [12,1,9,3,4] 0
def a4 : Tr := Tr.leaf [6,0,7,8,4,5] 0 [12,1,9,2,11] 1
def a5 : Tr := Tr.leaf [6,0,7,2,11] 3 [12,1,9,3,4] 0
def a6 : Tr := Tr.leaf [6,0,7,2,11,5] 0 [12,1,9,3,4] 0
def a7 : Tr := Tr.leaf [6,0,7,2,11] 0 [12,1,9,3,4] 0
def a8 : Tr := Tr.leaf [6,0,7,2,11] 2 [12,1,9,3,4] 0
def a9 : Tr := Tr.leaf [6,0,7,2,11,8] 3 [12,1,9,3,4] 0
def a10 : Tr := Tr.leaf [6,0,7,2,11,9] 3 [12,1,10,3,4] 0
def a11 : Tr := Tr.leaf [6,0,7,2,11,10] 3 [12,1,9,3,4] 0
def a12 : Tr := Tr.leaf [6,0,7,8,4,5] 0 [12,1,9,2,11] 0
def a13 : Tr := Tr.leaf [6,0,7,2,11,13] 1 [12,1,9,3,4] 0
def a14 : Tr := Tr.leaf [6,0,7,8,5] 0 [12,1,9,2,3,4] 0
def a15 : Tr := Tr.leaf [6,0,7,8] 0 [12,1,9,2,3,4] 0
def a16 : Tr := Tr.leaf [6,0,7,8] 2 [12,1,9,2,3,4] 0
def a17 : Tr := Tr.leaf [6,0,7,8,9,3,5] 0 [12,1,10,2,11,4] 0
def a18 : Tr := Tr.leaf [6,0,7,8,10,3,5] 0 [12,1,9,2,11,4] 0
def a19 : Tr := Tr.leaf [6,0,7,2] 1 [12,1,9,3,4] 0
def a20 : Tr := Tr.leaf [6,0,7,8,11,3,4,5] 0 [12,1,9,2] 1
def a21 : Tr := Tr.leaf [6,0,7,8,11,3,5] 0 [12,1,9,2,4] 0
def a22 : Tr := Tr.leaf [6,0,7,2,5] 0 [12,1,9,3,4] 0
def a23 : Tr := Tr.leaf [6,0,7,2] 0 [12,1,9,3,4] 0
def a24 : Tr := Tr.leaf [6,0,7,2] 2 [12,1,9,3,4] 0
def a25 : Tr := Tr.leaf [6,0,7,2,8] 3 [12,1,9,3,4] 0
def a26 : Tr := Tr.leaf [6,0,7,2,9] 3 [12,1,10,3,4] 0
def a27 : Tr := Tr.leaf [6,0,7,2,10] 3 [12,1,9,3,4] 0
def a28 : Tr := Tr.leaf [6,0,7,8,11,3,4,5] 0 [12,1,9,2] 0
def a29 : Tr := Tr.leaf [6,0,7,2,13] 1 [12,1,9,3,4] 0
def a30 : Tr := Tr.leaf [6,1,9,2] 1 [12,5,13,0,7,8] 0
def a31 : Tr := Tr.leaf [6,1,9,2,11] 1 [12,5,13,0,7,8] 0
def a32 : Tr := Tr.leaf [6,0,7,2,4] 1 [12,1,9,3,5,13] 1
def a33 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,13,2,4] 1
def a34 : Tr := Tr.leaf [6,0,7,1,9,2,4] 1 [12,5,13,3] 1
def a35 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13,4] 1
def a36 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13] 1
def a37 : Tr := Tr.leaf [6,0,8,1,9,3] 1 [12,5,13,7,2,4] 1
def a38 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13,8] 0
def a39 : Tr := Tr.leaf [6,0,7,1,10,2,4] 1 [12,5,13,9,3] 1
def a40 : Tr := Tr.leaf [6,0,7,1,9,2,4] 1 [12,5,13,10,3] 1
def a41 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13,11,4] 1
def a42 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13] 0
def a43 : Tr := Tr.leaf [6,1,9,2,3,4] 1 [12,5,13,0,7,8] 0
def a44 : Tr := Tr.leaf [6,1,9,2,3,4] 3 [12,5,13,0,7,8] 0
def a45 : Tr := Tr.leaf [6,1,9,2,3,4] 4 [12,5,13,0,7,8] 0
def a46 : Tr := Tr.leaf [6,1,9,2,3,4] 0 [12,5,13,0,7,8] 0
def a47 : Tr := Tr.leaf [6,1,9,2,3,4,7] 1 [12,5,13,0,8] 0
def a48 : Tr := Tr.leaf [6,1,9,3,4,8] 1 [12,5,13,0,7,2,11] 0
def a49 : Tr := Tr.leaf [6,1,9,2,3,4] 2 [12,5,13,0,7,8] 0
def a50 : Tr := Tr.leaf [6,1,9,2,3,4,10] 3 [12,5,13,0,7,8] 0
def a51 : Tr := Tr.leaf [6,1,9,2,3,4,11] 4 [12,5,13,0,7,8] 0
def a52 : Tr := Tr.leaf [6,1,9,2,3,4,13] 0 [12,5,0,7,8] 0
def a53 : Tr := Tr.leaf [6,0,7,2,4,13] 1 [12,1,9,3,5] 1
def a54 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,2,4] 1
def a55 : Tr := Tr.leaf [6,0,7,1,9,2,4,13] 1 [12,5,3] 1
def a56 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,4] 1
def a57 : Tr := Tr.leaf [6,0,8,1,9,3] 1 [12,5,7,2,4] 1
def a58 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,8] 0
def a59 : Tr := Tr.leaf [6,0,7,1,10,2,4,13] 1 [12,5,9,3] 1
def a60 : Tr := Tr.leaf [6,0,7,1,9,2,4,13] 1 [12,5,10,3] 1
def a61 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,11,4] 1
def a62 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5] 0
def a63 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3] 1
def a64 : Tr := Tr.leaf [6,1,9,2,3] 3 [12,5,13,0,7,8] 0
def a65 : Tr := Tr.leaf [6,1,9,2,3] 0 [12,5,13,0,7,8] 0
def a66 : Tr := Tr.leaf [6,0,8,2,4,5] 0 [12,1,9,3,7] 1
def a67 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3,8] 1
def a68 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3] 2
def a69 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3,10] 3
def a70 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3,11] 3
def a71 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,1,9,3] 0
def a72 : Tr := Tr.leaf [6,1,9,2,3,13] 0 [12,5,0,7,8] 0
def a73 : Tr := Tr.leaf [6,0,7,2,4] 1 [12,1,9,3,5] 1
def a74 : Tr := Tr.leaf [6,0,7,2,4] 3 [12,1,9,3,5] 1
def a75 : Tr := Tr.leaf [6,0,7,2,4] 0 [12,1,9,3,5] 1
def a76 : Tr := Tr.leaf [6,0,7,2,4] 2 [12,1,9,3,5] 1
def a77 : Tr := Tr.leaf [6,0,7,2,4,8] 3 [12,1,9,3,5] 1
def a78 : Tr := Tr.leaf [6,0,7,2,4,9] 3 [12,1,10,3,5] 1
def a79 : Tr := Tr.leaf [6,0,7,2,4,10] 3 [12,1,9,3,5] 1
def a80 : Tr := Tr.leaf [6,0,7,2,4,11] 4 [12,1,9,3,5] 1
def a81 : Tr := Tr.leaf [6,0,7,1,9,3,13] 1 [12,5,2,4] 1
def a82 : Tr := Tr.leaf [6,0,7,1,9,2,4] 1 [12,5,3] 1
def a83 : Tr := Tr.leaf [6,0,7,1,9,2,4] 3 [12,5,3] 1
def a84 : Tr := Tr.leaf [6,0,7,1,9,2,4] 5 [12,5,3] 1
def a85 : Tr := Tr.leaf [6,0,7,1,9,2,4] 0 [12,5,3] 1
def a86 : Tr := Tr.leaf [6,0,7,1,9,2,4] 2 [12,5,3] 1
def a87 : Tr := Tr.leaf [6,0,7,1,9,2,4,8] 3 [12,5,3] 1
def a88 : Tr := Tr.leaf [6,0,7,1,9,2,4] 4 [12,5,3] 1
def a89 : Tr := Tr.leaf [6,0,7,1,9,2,4,10] 5 [12,5,3] 1
def a90 : Tr := Tr.leaf [6,0,7,1,9,2,4,11] 6 [12,5,3] 1
def a91 : Tr := Tr.leaf [6,0,7,1,9,2,3,13] 1 [12,5,4] 1
def a92 : Tr := Tr.leaf [6,0,8,1,9,3,13] 1 [12,5,7,2,4] 1
def a93 : Tr := Tr.leaf [6,0,7,1,9,2,3,13] 1 [12,5,8] 0
def a94 : Tr := Tr.leaf [6,0,7,1,10,3,13] 1 [12,5,9,2,4] 1
def a95 : Tr := Tr.leaf [6,0,7,1,9,3,13] 1 [12,5,10,2,4] 1
def a96 : Tr := Tr.leaf [6,0,7,1,9,2,3,13] 1 [12,5,11,4] 1
def a97 : Tr := Tr.leaf [6,0,7,1,9,2,3,13] 1 [12,5] 0
def a98 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3,5,13] 1
def a99 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,13,2,11,4] 1
def a100 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,5,13,3] 1
def a101 : Tr := Tr.leaf [6,0,8,1,9,3] 1 [12,5,13,7,2,11,4] 1
def a102 : Tr := Tr.leaf [6,0,7,1,10,2,11,4] 1 [12,5,13,9,3] 1
def a103 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,5,13,10,3] 1
def a104 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3] 1
def a105 : Tr := Tr.leaf [6,0,8,2,11,4] 1 [12,1,9,3,7] 1
def a106 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3,8] 1
def a107 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3] 2
def a108 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3,10] 3
def a109 : Tr := Tr.leaf [6,1,9,2,3,11] 4 [12,5,13,0,7,8] 0
def a110 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3] 0
def a111 : Tr := Tr.leaf [6,0,7,2,11,4] 1 [12,1,9,3,5] 1
def a112 : Tr := Tr.leaf [6,0,7,1,9,3,4] 1 [12,5,2] 0
def a113 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,5,3] 1
def a114 : Tr := Tr.leaf [6,0,8,1,9,3,4] 1 [12,5,7,2] 0
def a115 : Tr := Tr.leaf [6,0,7,1,9,2,3,4] 1 [12,5,8] 0
def a116 : Tr := Tr.leaf [6,0,7,1,10,2,11,4] 1 [12,5,9,3] 1
def a117 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,5,10,3] 1
def a118 : Tr := Tr.leaf [6,0,7,1,9,2,3,4] 1 [12,5] 0
def a119 : Tr := Tr.leaf [6,1,9,3,4,8] 1 [12,5,13,0,7,2] 0
def a120 : Tr := Tr.leaf [6,0,7,2,11,4,13] 1 [12,1,9,3,5] 1
def a121 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,2,11,4] 1
def a122 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,13] 1 [12,5,3] 1
def a123 : Tr := Tr.leaf [6,0,8,1,9,3] 1 [12,5,7,2,11,4] 1
def a124 : Tr := Tr.leaf [6,0,7,1,10,2,11,4,13] 1 [12,5,9,3] 1
def a125 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,13] 1 [12,5,10,3] 1
def a126 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,1,9,3] 1
def a127 : Tr := Tr.leaf [6,0,8,2,11,4,5] 0 [12,1,9,3,7] 1
def a128 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,1,9,3,8] 1
def a129 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,1,9,3] 2
def a130 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,1,9,3,10] 3
def a131 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,1,9,3] 0
def a132 : Tr := Tr.leaf [6,0,7,1,9,3,4,13] 1 [12,5,2] 0
def a133 : Tr := Tr.leaf [6,0,8,1,9,3,4,13] 1 [12,5,7,2] 0
def a134 : Tr := Tr.leaf [6,0,7,1,9,2,3,4,13] 1 [12,5,8] 0
def a135 : Tr := Tr.leaf [6,0,7,1,9,2,3,4,13] 1 [12,5] 0
def a136 : Tr := Tr.leaf [6,0,7,8,13] 1 [12,1,9,2,3,4] 0
def a137 : Tr := Tr.leaf [6,0,7,1,9,3,5] 0 [12,2,11,4] 0
def a138 : Tr := Tr.leaf [6,0,7,1,9,2] 1 [12,3,4] 0
def a139 : Tr := Tr.leaf [6,0,7,1,9,2] 3 [12,3,4] 0
def a140 : Tr := Tr.leaf [6,0,7,1,9,10] 1 [12,3,4] 0
def a141 : Tr := Tr.leaf [6,0,7,1,9,10] 3 [12,3,4] 0
def a142 : Tr := Tr.leaf [6,1,9,10,4,5] 0 [12,3,0,7,2] 1
def a143 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,3,1,9] 1
def a144 : Tr := Tr.leaf [6,0,7,1,9,10,4,5] 0 [12,3,2] 1
def a145 : Tr := Tr.leaf [6,1,9,3] 0 [12,5,13,0,7,2,4] 1
def a146 : Tr := Tr.leaf [6,0,8,1,9,10,4,5] 0 [12,3,7,2] 1
def a147 : Tr := Tr.leaf [6,0,7,1,9,10,4,5] 0 [12,3,8,2] 1
def a148 : Tr := Tr.leaf [6,0,7,1,10,2,4,5] 0 [12,3,9] 1
def a149 : Tr := Tr.leaf [6,0,7,1,9,2,4,5] 0 [12,3,10] 1
def a150 : Tr := Tr.leaf [6,0,7,1,9,2,4,5] 0 [12,3,11] 1
def a151 : Tr := Tr.leaf [6,0,7,1,9,2,4,5] 0 [12,3] 0
def a152 : Tr := Tr.leaf [6,1,9,10,4,5] 0 [12,3,13,0,7,2] 1
def a153 : Tr := Tr.leaf [6,0,7,1,9,10,5] 0 [12,3,4] 0
def a154 : Tr := Tr.leaf [6,0,7,1,9,10] 0 [12,3,4] 0
def a155 : Tr := Tr.leaf [6,0,7,1,9,10] 2 [12,3,4] 0
def a156 : Tr := Tr.leaf [6,0,7,1,9,10,8] 3 [12,3,4] 0
def a157 : Tr := Tr.leaf [6,0,7,1,9,10] 4 [12,3,4] 0
def a158 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [12,3,0,7,2] 1
def a159 : Tr := Tr.leaf [6,0,7,1,9,10,11,4,5] 0 [12,3,2] 1
def a160 : Tr := Tr.leaf [6,0,8,1,9,10,11,4,5] 0 [12,3,7,2] 1
def a161 : Tr := Tr.leaf [6,0,7,1,9,10,11,4,5] 0 [12,3,8,2] 1
def a162 : Tr := Tr.leaf [6,1,9,10,11,4,5] 0 [12,3,13,0,7,2] 1
def a163 : Tr := Tr.leaf [6,0,7,8] 1 [12,3,4] 0
def a164 : Tr := Tr.leaf [6,1,9,2,4,5] 0 [12,3,0,7,8] 1
def a165 : Tr := Tr.leaf [6,0,7,1,9,2,11] 1 [12,3,4] 0
def a166 : Tr := Tr.leaf [6,0,7,1,9,2,11] 3 [12,3,4] 0
def a167 : Tr := Tr.leaf [6,0,7,1,9,2,11] 5 [12,3,4] 0
def a168 : Tr := Tr.leaf [6,0,7,1,9,2,11,5] 0 [12,3,4] 0
def a169 : Tr := Tr.leaf [6,0,7,1,9,2,11] 0 [12,3,4] 0
def a170 : Tr := Tr.leaf [6,0,7,1,9,2,11] 2 [12,3,4] 0
def a171 : Tr := Tr.leaf [6,0,7,1,9,2,11,8] 3 [12,3,4] 0
def a172 : Tr := Tr.leaf [6,0,7,1,9,2,11] 4 [12,3,4] 0
def a173 : Tr := Tr.leaf [6,0,7,1,9,2,11,10] 5 [12,3,4] 0
def a174 : Tr := Tr.leaf [6,0,7,2,3] 1 [12,5,13,1,9,10] 0
def a175 : Tr := Tr.leaf [6,0,7,1,9,2,4] 1 [12,3,5,13] 1
def a176 : Tr := Tr.leaf [6,0,7,1,9,2,4] 3 [12,3,5,13] 1
def a177 : Tr := Tr.leaf [6,0,7,1,9,2,4] 5 [12,3,5,13] 1
def a178 : Tr := Tr.leaf [6,1,9,3,4] 3 [12,5,13,0,7,2,11] 0
def a179 : Tr := Tr.leaf [6,0,7,1,9,2,4] 0 [12,3,5,13] 1
def a180 : Tr := Tr.leaf [6,0,7,1,9,2,4] 2 [12,3,5,13] 1
def a181 : Tr := Tr.leaf [6,0,7,1,9,2,4,8] 3 [12,3,5,13] 1
def a182 : Tr := Tr.leaf [6,0,7,1,9,2,4] 4 [12,3,5,13] 1
def a183 : Tr := Tr.leaf [6,0,7,1,9,2,4,10] 5 [12,3,5,13] 1
def a184 : Tr := Tr.leaf [6,0,7,1,9,2,4,11] 6 [12,3,5,13] 1
def a185 : Tr := Tr.leaf [6,1,9,3,4,13] 3 [12,5,0,7,2,11] 0
def a186 : Tr := Tr.leaf [6,0,7,2,3] 1 [12,5,1,9,10] 0
def a187 : Tr := Tr.leaf [6,0,7,1,9,2,4,13] 1 [12,3,5] 1
def a188 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,8,4] 1
def a189 : Tr := Tr.leaf [6,0,7,1,10,2,4,13] 1 [12,3,5,9] 1
def a190 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,10] 0
def a191 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13,8,4] 1
def a192 : Tr := Tr.leaf [6,0,7,1,10,3] 1 [12,5,13,9,2,4] 1
def a193 : Tr := Tr.leaf [6,0,7,1,9,2,3] 1 [12,5,13,10] 0
def a194 : Tr := Tr.leaf [6,0,7,1,9,2,11,13] 1 [12,3,4] 0
def a195 : Tr := Tr.leaf [6,0,7,8,5] 0 [12,3,4] 0
def a196 : Tr := Tr.leaf [6,0,7,8] 0 [12,3,4] 0
def a197 : Tr := Tr.leaf [6,0,7,8] 2 [12,3,4] 0
def a198 : Tr := Tr.leaf [6,1,10,2,4,5] 0 [12,3,0,7,8,9] 1
def a199 : Tr := Tr.leaf [6,1,9,2,4,5] 0 [12,3,0,7,8,10] 1
def a200 : Tr := Tr.leaf [6,1,9,2,4,5] 0 [12,3,0,7,8,11] 1
def a201 : Tr := Tr.leaf [6,1,9,2,4,5] 0 [12,3,0,7,8] 0
def a202 : Tr := Tr.leaf [6,0,7,8,13] 1 [12,3,4] 0
def a203 : Tr := Tr.leaf [6,0,7,2,3] 3 [12,5,13,1,9,10] 0
def a204 : Tr := Tr.leaf [6,2,3] 1 [12,5,13,0,7,1,9,10] 0
def a205 : Tr := Tr.leaf [6,3,2] 1 [12,5,13,0,7,1,9,10] 0
def a206 : Tr := Tr.leaf [6,4,5] 0 [12,3,2] 1
def a207 : Tr := Tr.leaf [6,5] 0 [12,3,2] 1
def a208 : Tr := Tr.leaf [6,7,2,3] 2 [12,5,13,0,8,1,9,10] 0
def a209 : Tr := Tr.leaf [6,8,2,3] 2 [12,5,13,0,7,1,9,10] 0
def a210 : Tr := Tr.leaf [6,9,2,3] 2 [12,5,13,0,7,1,10] 0
def a211 : Tr := Tr.leaf [6,0,7,1,9,3,4] 1 [12,5,13,2,11] 0
def a212 : Tr := Tr.leaf [6,0,7,1,9,3,4] 3 [12,5,13,2,11] 0
def a213 : Tr := Tr.leaf [6,10,2,4] 2 [12,3,5,13,0,7,1,9] 1
def a214 : Tr := Tr.leaf [6,0,7,1,9,3,4] 5 [12,5,13,2,11] 0
def a215 : Tr := Tr.leaf [6,0,7,1,9,3,4] 0 [12,5,13,2,11] 0
def a216 : Tr := Tr.leaf [6,0,7,1,9,3,4] 2 [12,5,13,2,11] 0
def a217 : Tr := Tr.leaf [6,0,7,1,9,3,4,8] 3 [12,5,13,2,11] 0
def a218 : Tr := Tr.leaf [6,0,7,1,9,3,4] 4 [12,5,13,2,11] 0
def a219 : Tr := Tr.leaf [6,0,7,1,9,3,4,10] 5 [12,5,13,2,11] 0
def a220 : Tr := Tr.leaf [6,10,2,4,11] 3 [12,3,5,13,0,7,1,9] 1
def a221 : Tr := Tr.leaf [6,1,9,3,4,13] 0 [12,5,0,7,2,11] 0
def a222 : Tr := Tr.leaf [6,0,7,2,3] 3 [12,5,1,9,10] 0
def a223 : Tr := Tr.leaf [6,0,7,1,9,3,4,13] 1 [12,5,2,11] 0
def a224 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,4] 1
def a225 : Tr := Tr.leaf [6,0,8,1,9,3,4,13] 1 [12,5,7,2,11] 0
def a226 : Tr := Tr.leaf [6,0,7,1,9,3,4,13] 1 [12,5,8,2,11] 0
def a227 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,10] 0
def a228 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,11,4] 1
def a229 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5] 0
def a230 : Tr := Tr.leaf [6,11,3,2] 2 [12,5,13,0,7,1,9,10] 0
def a231 : Tr := Tr.leaf [6,0,7,8] 1 [12,3,2] 1
def a232 : Tr := Tr.leaf [6,1,9,2,4] 3 [12,3,5,13,0,7,8] 1
def a233 : Tr := Tr.leaf [6,1,9,2,4,11] 4 [12,3,5,13,0,7,8] 1
def a234 : Tr := Tr.leaf [6,1,9,2,4,13] 3 [12,3,5,0,7,8] 1
def a235 : Tr := Tr.leaf [6,0,7,1,9,2,4,13] 1 [12,3,5,8] 1
def a236 : Tr := Tr.leaf [6,0,7,8,4,5] 0 [12,3,2] 1
def a237 : Tr := Tr.leaf [6,0,7,8,5] 0 [12,3,2] 1
def a238 : Tr := Tr.leaf [6,0,7,8] 0 [12,3,2] 1
def a239 : Tr := Tr.leaf [6,0,7,8] 2 [12,3,2] 1
def a240 : Tr := Tr.leaf [6,0,7,1] 1 [12,3,2] 1
def a241 : Tr := Tr.leaf [6,1,2,3] 2 [12,5,13,0,7,8,9,10] 0
def a242 : Tr := Tr.leaf [6,1,3,2] 2 [12,5,13,0,7,8,9,10] 0
def a243 : Tr := Tr.leaf [6,0,7,1,4,5] 0 [12,3,2] 1
def a244 : Tr := Tr.leaf [6,0,7,1,5] 0 [12,3,2] 1
def a245 : Tr := Tr.leaf [6,0,7,1] 0 [12,3,2] 1
def a246 : Tr := Tr.leaf [6,0,7,1] 2 [12,3,2] 1
def a247 : Tr := Tr.leaf [6,0,7,1,8] 3 [12,3,2] 1
def a248 : Tr := Tr.leaf [6,0,7,1,11,4,5] 0 [12,3,2] 1
def a249 : Tr := Tr.leaf [6,1,10,2,4] 3 [12,3,5,13,0,7,8,9] 1
def a250 : Tr := Tr.leaf [6,1,10,2,4,11] 4 [12,3,5,13,0,7,8,9] 1
def a251 : Tr := Tr.leaf [6,0,7,1,13] 1 [12,3,2] 1
def a252 : Tr := Tr.leaf [6,1,9,2,3] 3 [12,5,13,0,7,8,10] 0
def a253 : Tr := Tr.leaf [6,0,7,8,11,4,5] 0 [12,3,2] 1
def a254 : Tr := Tr.leaf [6,0,7,8,13] 1 [12,3,2] 1
def a255 : Tr := Tr.leaf [6,13] 0 [12,3,2] 1
def a256 : Tr := Tr.leaf [6,0,7,1,9,2,11] 1 [12,3,4,5,13] 1
def a257 : Tr := Tr.leaf [6,0,7,1,9,2,11] 3 [12,3,4,5,13] 1
def a258 : Tr := Tr.leaf [6,0,7,1,9,2,11] 5 [12,3,4,5,13] 1
def a259 : Tr := Tr.leaf [6,0,7,1,9,2,11] 0 [12,3,4,5,13] 1
def a260 : Tr := Tr.leaf [6,0,7,1,9,2,11] 2 [12,3,4,5,13] 1
def a261 : Tr := Tr.leaf [6,0,7,1,9,2,11,8] 3 [12,3,4,5,13] 1
def a262 : Tr := Tr.leaf [6,0,7,1,9,2,11] 4 [12,3,4,5,13] 1
def a263 : Tr := Tr.leaf [6,0,7,1,9,2,11,10] 5 [12,3,4,5,13] 1
def a264 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,13,4] 1
def a265 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,13] 1
def a266 : Tr := Tr.leaf [6,0,8,2,3] 3 [12,5,13,7,1,9,10] 0
def a267 : Tr := Tr.leaf [6,0,7,2,3] 3 [12,5,13,8,1,9,10] 0
def a268 : Tr := Tr.leaf [6,0,7,2,3] 3 [12,5,13,9,10] 0
def a269 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,13,10] 0
def a270 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,13,11,4] 1
def a271 : Tr := Tr.leaf [6,0,7,1,9,2,3] 5 [12,5,13] 0
def a272 : Tr := Tr.leaf [6,0,8,2,4,5] 0 [12,3,7,1,9] 1
def a273 : Tr := Tr.leaf [6,0,7,2,4,5] 0 [12,3,8,1,9] 1
def a274 : Tr := Tr.leaf [6,1,9,3,13] 0 [12,5,0,7,2,4] 1
def a275 : Tr := Tr.leaf [6,0,7,2,3,13] 1 [12,5,1,9,10] 0
def a276 : Tr := Tr.leaf [6,0,7,1,9,2,4] 1 [12,3,5] 1
def a277 : Tr := Tr.leaf [6,0,7,1,9,2,4] 3 [12,3,5] 1
def a278 : Tr := Tr.leaf [6,0,7,1,9,2,4] 5 [12,3,5] 1
def a279 : Tr := Tr.leaf [6,0,7,1,9,2,4] 0 [12,3,5] 1
def a280 : Tr := Tr.leaf [6,0,7,1,9,2,4] 2 [12,3,5] 1
def a281 : Tr := Tr.leaf [6,0,7,1,9,2,4,8] 3 [12,3,5] 1
def a282 : Tr := Tr.leaf [6,0,7,1,9,2,4] 4 [12,3,5] 1
def a283 : Tr := Tr.leaf [6,0,7,1,9,2,4,10] 5 [12,3,5] 1
def a284 : Tr := Tr.leaf [6,0,7,1,9,2,4,11] 6 [12,3,5] 1
def a285 : Tr := Tr.leaf [6,0,7,1,9,3,13] 1 [12,5,8,2,4] 1
def a286 : Tr := Tr.leaf [6,0,7,1,9,2,3,13] 1 [12,5,10] 0
def a287 : Tr := Tr.leaf [6,0,7,1,9,10,13] 1 [12,3,4] 0
def a288 : Tr := Tr.leaf [6,0,7,1,9,2,5] 0 [12,3,4] 0
def a289 : Tr := Tr.leaf [6,0,7,1,9,2] 0 [12,3,4] 0
def a290 : Tr := Tr.leaf [6,0,7,1,9,2] 2 [12,3,4] 0
def a291 : Tr := Tr.leaf [6,0,7,1,9,2,8] 3 [12,3,4] 0
def a292 : Tr := Tr.leaf [6,0,7,1,9,2] 4 [12,3,4] 0
def a293 : Tr := Tr.leaf [6,0,7,1,9,2,10] 5 [12,3,4] 0
def a294 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,3,1,9] 1
def a295 : Tr := Tr.leaf [6,1,9,3] 0 [12,5,13,0,7,2,11,4] 1
def a296 : Tr := Tr.leaf [6,0,7,1,10,2,11,4,5] 0 [12,3,9] 1
def a297 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,5] 0 [12,3,10] 1
def a298 : Tr := Tr.leaf [6,0,7,1,9,10,4,5] 0 [12,3,11] 1
def a299 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,5] 0 [12,3] 0
def a300 : Tr := Tr.leaf [6,1,9,3,11] 3 [12,5,13,0,7,2] 0
def a301 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,3,5,13] 1
def a302 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 3 [12,3,5,13] 1
def a303 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 5 [12,3,5,13] 1
def a304 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 0 [12,3,5,13] 1
def a305 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 2 [12,3,5,13] 1
def a306 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,8] 3 [12,3,5,13] 1
def a307 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 4 [12,3,5,13] 1
def a308 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,10] 5 [12,3,5,13] 1
def a309 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 6 [12,3,5,13] 1
def a310 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,13] 1 [12,3,5] 1
def a311 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,8,2,11,4] 1
def a312 : Tr := Tr.leaf [6,0,7,1,10,2,11,4,13] 1 [12,3,5,9] 1
def a313 : Tr := Tr.leaf [6,0,7,1,9,3] 1 [12,5,13,8,2,11,4] 1
def a314 : Tr := Tr.leaf [6,0,7,1,10,3] 1 [12,5,13,9,2,11,4] 1
def a315 : Tr := Tr.leaf [6,0,7,1,9,3,4] 1 [12,5,13,2] 0
def a316 : Tr := Tr.leaf [6,0,8,1,9,3,4] 1 [12,5,13,7,2] 0
def a317 : Tr := Tr.leaf [6,0,7,1,9,3,4] 1 [12,5,13,8,2] 0
def a318 : Tr := Tr.leaf [6,0,7,1,10,2,11,4] 1 [12,3,5,13,9] 1
def a319 : Tr := Tr.leaf [6,1,9,3,4] 1 [12,5,13,0,7,2] 0
def a320 : Tr := Tr.leaf [6,1,9,2,11,4] 3 [12,3,5,13,0,7,8] 1
def a321 : Tr := Tr.leaf [6,1,10,2,11,4] 3 [12,3,5,13,0,7,8,9] 1
def a322 : Tr := Tr.leaf [6,1,9,3,4] 3 [12,5,13,0,7,2] 0
def a323 : Tr := Tr.leaf [6,1,9,3,4] 0 [12,5,13,0,7,2] 0
def a324 : Tr := Tr.leaf [6,1,9,3,4,7] 1 [12,5,13,0,8,2] 0
def a325 : Tr := Tr.leaf [6,1,9,3,4] 2 [12,5,13,0,7,2] 0
def a326 : Tr := Tr.leaf [6,1,9,3,4,10] 3 [12,5,13,0,7,2] 0
def a327 : Tr := Tr.leaf [6,1,9,3,4,11] 3 [12,5,13,0,7,2] 0
def a328 : Tr := Tr.leaf [6,1,9,3,4,13] 0 [12,5,0,7,2] 0
def a329 : Tr := Tr.leaf [6,0,7,1,9,3,4,13] 1 [12,5,8,2] 0
def a330 : Tr := Tr.leaf [6,0,8,2,11,4,5] 0 [12,3,7,1,9] 1
def a331 : Tr := Tr.leaf [6,0,7,2,11,4,5] 0 [12,3,8,1,9] 1
def a332 : Tr := Tr.leaf [6,1,9,3,13] 0 [12,5,0,7,2,11,4] 1
def a333 : Tr := Tr.leaf [6,0,7,1,9,3,13] 1 [12,5,2,11,4] 1
def a334 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 1 [12,3,5] 1
def a335 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 3 [12,3,5] 1
def a336 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 5 [12,3,5] 1
def a337 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 0 [12,3,5] 1
def a338 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 2 [12,3,5] 1
def a339 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,8] 3 [12,3,5] 1
def a340 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 4 [12,3,5] 1
def a341 : Tr := Tr.leaf [6,0,7,1,9,2,11,4,10] 5 [12,3,5] 1
def a342 : Tr := Tr.leaf [6,0,7,1,9,2,11,4] 6 [12,3,5] 1
def a343 : Tr := Tr.leaf [6,0,8,1,9,3,13] 1 [12,5,7,2,11,4] 1
def a344 : Tr := Tr.leaf [6,0,7,1,9,3,13] 1 [12,5,8,2,11,4] 1
def a345 : Tr := Tr.leaf [6,0,7,1,10,3,13] 1 [12,5,9,2,11,4] 1
def a346 : Tr := Tr.leaf [6,0,7,1,9,2,13] 1 [12,3,4] 0
def a347 : Tr := Tr.leaf [6,0,7,1,9,2,3,5] 0 [12,4] 0
def a348 : Tr := Tr.leaf [6,0,8,1,9,3,5] 0 [12,7,2,11,4] 0
def a349 : Tr := Tr.leaf [6,0,7,1,9,3,5] 0 [12,8,2,11,4] 0
def a350 : Tr := Tr.leaf [6,0,7,1,10,3,5] 0 [12,9,2,11,4] 0
def a351 : Tr := Tr.leaf [6,0,7,1,9,3,5] 0 [12,10,2,11,4] 0
def a352 : Tr := Tr.leaf [6,0,7,1,9,2,3,5] 0 [12,11,4] 0
def a353 : Tr := Tr.leaf [6,1,9,3,5] 0 [12,13,0,7,2,11,4] 0

def T1 : Tr :=
(B 3 0 (B 11 0 a3
(B 11 1 a31
(B 11 2 a5
(B 11 5 a6
(B 11 6 a7
(B 11 7 a8
(B 11 8 a9
(B 11 9 a10
(B 11 10 a11
(B 11 12 (B 4 0 (B 13 1 a32
(B 13 2 a33
(B 13 3 a34
(B 13 4 a35
(B 13 5 a36
(B 13 7 a37
(B 13 8 a38
(B 13 9 a39
(B 13 10 a40
(B 13 11 a41
(B 13 12 a42
(X 13))))))))))))
(B 4 1 a43
(B 4 2 a44
(B 4 3 a45
(B 4 6 a46
(B 4 7 a47
(B 4 8 a48
(B 4 9 a49
(B 4 10 a50
(B 4 11 a51
(B 4 13 (B 5 0 a52
(B 5 1 a53
(B 5 2 a54
(B 5 3 a55
(B 5 4 a56
(B 5 7 a57
(B 5 8 a58
(B 5 9 a59
(B 5 10 a60
(B 5 11 a61
(B 5 12 a62
(X 5))))))))))))
(X 4))))))))))))
(B 11 13 a13
(X 11))))))))))))
(B 3 1 a63
(B 3 2 a64
(B 3 6 a65
(B 3 7 a66
(B 3 8 a67
(B 3 9 a68
(B 3 10 a69
(B 3 11 a70
(B 3 12 a71
(B 3 13 (B 5 0 a72
(B 5 1 (B 4 0 a73
(B 4 1 a43
(B 4 2 a74
(B 4 3 a45
(B 4 6 a75
(B 4 7 a76
(B 4 8 a77
(B 4 9 a78
(B 4 10 a79
(B 4 11 a80
(B 4 13 a53
(X 4))))))))))))
(B 5 2 a81
(B 5 3 (B 4 0 a82
(B 4 1 a83
(B 4 2 a84
(B 4 3 a45
(B 4 6 a85
(B 4 7 a86
(B 4 8 a87
(B 4 9 a88
(B 4 10 a89
(B 4 11 a90
(B 4 13 a55
(X 4))))))))))))
(B 5 4 a91
(B 5 7 a92
(B 5 8 a93
(B 5 9 a94
(B 5 10 a95
(B 5 11 a96
(B 5 12 a97
(X 5))))))))))))
(X 3))))))))))))

def T2 : Tr :=
(B 4 0 (B 3 0 (B 13 1 a98
(B 13 2 a99
(B 13 3 a100
(B 13 4 a35
(B 13 5 a36
(B 13 7 a101
(B 13 8 a38
(B 13 9 a102
(B 13 10 a103
(B 13 11 a41
(B 13 12 a42
(X 13))))))))))))
(B 3 1 a104
(B 3 2 a64
(B 3 6 a65
(B 3 7 a105
(B 3 8 a106
(B 3 9 a107
(B 3 10 a108
(B 3 11 a109
(B 3 12 a110
(B 3 13 (B 5 0 a72
(B 5 1 a111
(B 5 2 a112
(B 5 3 a113
(B 5 4 a91
(B 5 7 a114
(B 5 8 a115
(B 5 9 a116
(B 5 10 a117
(B 5 11 a96
(B 5 12 a118
(X 5))))))))))))
(X 3))))))))))))
(B 4 1 a43
(B 4 2 a44
(B 4 3 a45
(B 4 6 a46
(B 4 7 a47
(B 4 8 a119
(B 4 9 a49
(B 4 10 a50
(B 4 11 a51
(B 4 13 (B 3 0 (B 5 0 a52
(B 5 1 a120
(B 5 2 a121
(B 5 3 a122
(B 5 4 a56
(B 5 7 a123
(B 5 8 a58
(B 5 9 a124
(B 5 10 a125
(B 5 11 a61
(B 5 12 a62
(X 5))))))))))))
(B 3 1 a126
(B 3 2 a64
(B 3 6 a65
(B 3 7 a127
(B 3 8 a128
(B 3 9 a129
(B 3 10 a130
(B 3 11 a109
(B 3 12 a131
(B 3 13 (B 5 0 a52
(B 5 1 a120
(B 5 2 a132
(B 5 3 a122
(B 5 4 a91
(B 5 7 a133
(B 5 8 a134
(B 5 9 a124
(B 5 10 a125
(B 5 11 a96
(B 5 12 a135
(X 5))))))))))))
(X 3))))))))))))
(X 4))))))))))))

def T3 : Tr :=
(B 8 0 a231
(B 8 3 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 4 0 a211
(B 4 1 a212
(B 4 2 a232
(B 4 3 a214
(B 4 6 a215
(B 4 7 a216
(B 4 8 a217
(B 4 9 a218
(B 4 10 a219
(B 4 11 a233
(B 4 13 (B 5 0 a234
(B 5 1 a222
(B 5 2 a223
(B 5 3 a187
(B 5 4 a224
(B 5 7 a225
(B 5 8 a235
(B 5 9 a189
(B 5 10 a227
(B 5 11 a228
(B 5 12 a229
(X 5))))))))))))
(X 4))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 8 4 a236
(B 8 5 a237
(B 8 6 a238
(B 8 7 a239
(B 8 9 (B 1 0 a240
(B 1 2 a241
(B 1 3 a242
(B 1 4 a243
(B 1 5 a244
(B 1 6 a245
(B 1 7 a246
(B 1 8 a247
(B 1 11 a248
(B 1 12 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 4 0 a211
(B 4 1 a212
(B 4 2 a249
(B 4 3 a214
(B 4 6 a215
(B 4 7 a216
(B 4 8 a217
(B 4 9 a218
(B 4 10 a219
(B 4 11 a250
(B 4 13 (B 5 0 a221
(B 5 1 a222
(B 5 2 a223
(B 5 3 a187
(B 5 4 a224
(B 5 7 a225
(B 5 8 a226
(B 5 9 a189
(B 5 10 a227
(B 5 11 a228
(B 5 12 a229
(X 5))))))))))))
(X 4))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 1 13 a251
(X 1))))))))))))
(B 8 10 a252
(B 8 11 a253
(B 8 12 a64
(B 8 13 a254
(X 8))))))))))))

def T4 : Tr :=
(B 13 1 a203
(B 13 2 (B 6 2 a204
(B 6 3 a205
(B 6 4 a206
(B 6 5 a207
(B 6 7 a208
(B 6 8 a209
(B 6 9 a210
(B 6 10 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 4 0 a211
(B 4 1 a212
(B 4 2 a213
(B 4 3 a214
(B 4 6 a215
(B 4 7 a216
(B 4 8 a217
(B 4 9 a218
(B 4 10 a219
(B 4 11 a220
(B 4 13 (B 5 0 a221
(B 5 1 a222
(B 5 2 a223
(B 5 3 a187
(B 5 4 a224
(B 5 7 a225
(B 5 8 a226
(B 5 9 a189
(B 5 10 a227
(B 5 11 a228
(B 5 12 a229
(X 5))))))))))))
(X 4))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 6 11 a230
(B 6 12 T3
(B 6 13 a255
(X 6))))))))))))
(B 13 3 (B 11 0 a256
(B 11 1 a257
(B 11 2 a258
(B 11 5 a168
(B 11 6 a259
(B 11 7 a260
(B 11 8 a261
(B 11 9 a262
(B 11 10 a263
(B 11 12 (B 4 0 a175
(B 4 1 a176
(B 4 2 a177
(B 4 3 a178
(B 4 6 a179
(B 4 7 a180
(B 4 8 a181
(B 4 9 a182
(B 4 10 a183
(B 4 11 a184
(B 4 13 (B 5 0 a185
(B 5 1 a222
(B 5 2 a223
(B 5 3 a187
(B 5 4 a224
(B 5 7 a225
(B 5 8 a226
(B 5 9 a189
(B 5 10 a227
(B 5 11 a228
(B 5 12 a229
(X 5))))))))))))
(X 4))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 13 4 a264
(B 13 5 a265
(B 13 7 a266
(B 13 8 a267
(B 13 9 a268
(B 13 10 a269
(B 13 11 a270
(B 13 12 a271
(X 13))))))))))))

def T5 : Tr :=
(B 3 0 (B 8 0 a163
(B 8 3 a164
(B 8 4 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 13 1 a174
(B 13 2 a33
(B 13 3 (B 4 0 a175
(B 4 1 a176
(B 4 2 a177
(B 4 3 a178
(B 4 6 a179
(B 4 7 a180
(B 4 8 a181
(B 4 9 a182
(B 4 10 a183
(B 4 11 a184
(B 4 13 (B 5 0 a185
(B 5 1 a186
(B 5 2 a54
(B 5 3 a187
(B 5 4 a56
(B 5 7 a57
(B 5 8 a188
(B 5 9 a189
(B 5 10 a190
(B 5 11 a61
(B 5 12 a62
(X 5))))))))))))
(X 4))))))))))))
(B 13 4 a35
(B 13 5 a36
(B 13 7 a37
(B 13 8 a191
(B 13 9 a192
(B 13 10 a193
(B 13 11 a41
(B 13 12 a42
(X 13))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 8 5 a195
(B 8 6 a196
(B 8 7 a197
(B 8 9 a198
(B 8 10 a199
(B 8 11 a200
(B 8 12 a201
(B 8 13 a202
(X 8))))))))))))
(B 3 1 a143
(B 3 2 T4
(B 3 6 a145
(B 3 7 a272
(B 3 8 a273
(B 3 9 a148
(B 3 10 a149
(B 3 11 a150
(B 3 12 a151
(B 3 13 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 5 0 a274
(B 5 1 a275
(B 5 2 a81
(B 5 3 (B 4 0 a276
(B 4 1 a277
(B 4 2 a278
(B 4 3 a178
(B 4 6 a279
(B 4 7 a280
(B 4 8 a281
(B 4 9 a282
(B 4 10 a283
(B 4 11 a284
(B 4 13 a187
(X 4))))))))))))
(B 5 4 a91
(B 5 7 a92
(B 5 8 a285
(B 5 9 a94
(B 5 10 a286
(B 5 11 a96
(B 5 12 a97
(X 5))))))))))))
(B 11 13 a194
(X 11))))))))))))
(X 3))))))))))))

def T6 : Tr :=
(B 3 0 (B 11 0 a165
(B 11 1 a166
(B 11 2 a167
(B 11 5 a168
(B 11 6 a169
(B 11 7 a170
(B 11 8 a171
(B 11 9 a172
(B 11 10 a173
(B 11 12 (B 13 1 a174
(B 13 2 a99
(B 13 3 (B 4 0 a301
(B 4 1 a302
(B 4 2 a303
(B 4 3 a178
(B 4 6 a304
(B 4 7 a305
(B 4 8 a306
(B 4 9 a307
(B 4 10 a308
(B 4 11 a309
(B 4 13 (B 5 0 a185
(B 5 1 a186
(B 5 2 a121
(B 5 3 a310
(B 5 4 a56
(B 5 7 a123
(B 5 8 a311
(B 5 9 a312
(B 5 10 a190
(B 5 11 a61
(B 5 12 a62
(X 5))))))))))))
(X 4))))))))))))
(B 13 4 a35
(B 13 5 a36
(B 13 7 a101
(B 13 8 a313
(B 13 9 a314
(B 13 10 a193
(B 13 11 a41
(B 13 12 a42
(X 13))))))))))))
(B 11 13 a194
(X 11))))))))))))
(B 3 1 a294
(B 3 2 (B 4 0 (B 13 1 a203
(B 13 2 a315
(B 13 3 a301
(B 13 4 a264
(B 13 5 a265
(B 13 7 a316
(B 13 8 a317
(B 13 9 a318
(B 13 10 a269
(B 13 11 a270
(B 13 12 a271
(X 13))))))))))))
(B 4 1 a319
(B 4 2 (B 8 0 a231
(B 8 3 a320
(B 8 4 a236
(B 8 5 a237
(B 8 6 a238
(B 8 7 a239
(B 8 9 a321
(B 8 10 a252
(B 8 11 a253
(B 8 12 a64
(B 8 13 a254
(X 8))))))))))))
(B 4 3 a322
(B 4 6 a323
(B 4 7 a324
(B 4 8 a119
(B 4 9 a325
(B 4 10 a326
(B 4 11 a327
(B 4 13 (B 5 0 a328
(B 5 1 a222
(B 5 2 a132
(B 5 3 a310
(B 5 4 a224
(B 5 7 a133
(B 5 8 a329
(B 5 9 a312
(B 5 10 a227
(B 5 11 a228
(B 5 12 a229
(X 5))))))))))))
(X 4))))))))))))
(B 3 6 a295
(B 3 7 a330
(B 3 8 a331
(B 3 9 a296
(B 3 10 a297
(B 3 11 a300
(B 3 12 a299
(B 3 13 (B 5 0 a332
(B 5 1 a275
(B 5 2 a333
(B 5 3 (B 4 0 a334
(B 4 1 a335
(B 4 2 a336
(B 4 3 a322
(B 4 6 a337
(B 4 7 a338
(B 4 8 a339
(B 4 9 a340
(B 4 10 a341
(B 4 11 a342
(B 4 13 a310
(X 4))))))))))))
(B 5 4 a91
(B 5 7 a343
(B 5 8 a344
(B 5 9 a345
(B 5 10 a286
(B 5 11 a96
(B 5 12 a97
(X 5))))))))))))
(X 3))))))))))))

def T7 : Tr :=
(B 2 0 a138
(B 2 1 a139
(B 2 4 (B 10 0 a140
(B 10 1 a141
(B 10 4 (B 3 0 a142
(B 3 1 a143
(B 3 2 a144
(B 3 6 a145
(B 3 7 a146
(B 3 8 a147
(B 3 9 a148
(B 3 10 a149
(B 3 11 a150
(B 3 12 a151
(B 3 13 a152
(X 3))))))))))))
(B 10 5 a153
(B 10 6 a154
(B 10 7 a155
(B 10 8 a156
(B 10 9 a157
(B 10 11 (B 3 0 a158
(B 3 1 a143
(B 3 2 a159
(B 3 6 a145
(B 3 7 a160
(B 3 8 a161
(B 3 9 a148
(B 3 10 a149
(B 3 11 a150
(B 3 12 a151
(B 3 13 a162
(X 3))))))))))))
(B 10 12 T5
(B 10 13 a287
(X 10))))))))))))
(B 2 5 a288
(B 2 6 a289
(B 2 7 a290
(B 2 8 a291
(B 2 9 a292
(B 2 10 a293
(B 2 12 (B 10 0 a140
(B 10 1 a141
(B 10 4 (B 3 0 a142
(B 3 1 a294
(B 3 2 a144
(B 3 6 a295
(B 3 7 a146
(B 3 8 a147
(B 3 9 a296
(B 3 10 a297
(B 3 11 a298
(B 3 12 a299
(B 3 13 a152
(X 3))))))))))))
(B 10 5 a153
(B 10 6 a154
(B 10 7 a155
(B 10 8 a156
(B 10 9 a157
(B 10 11 (B 3 0 a158
(B 3 1 a294
(B 3 2 a159
(B 3 6 a295
(B 3 7 a160
(B 3 8 a161
(B 3 9 a296
(B 3 10 a297
(B 3 11 a300
(B 3 12 a299
(B 3 13 a162
(X 3))))))))))))
(B 10 12 T6
(B 10 13 a287
(X 10))))))))))))
(B 2 13 a346
(X 2))))))))))))

def T0 : Tr :=
(B 12 0 a0
(B 12 1 (B 8 0 a1
(B 8 3 a2
(B 8 4 (B 11 0 a3
(B 11 1 a4
(B 11 2 a5
(B 11 5 a6
(B 11 6 a7
(B 11 7 a8
(B 11 8 a9
(B 11 9 a10
(B 11 10 a11
(B 11 12 a12
(B 11 13 a13
(X 11))))))))))))
(B 8 5 a14
(B 8 6 a15
(B 8 7 a16
(B 8 9 a17
(B 8 10 a18
(B 8 11 (B 2 0 a19
(B 2 1 a20
(B 2 4 a21
(B 2 5 a22
(B 2 6 a23
(B 2 7 a24
(B 2 8 a25
(B 2 9 a26
(B 2 10 a27
(B 2 12 a28
(B 2 13 a29
(X 2))))))))))))
(B 8 12 (B 2 0 a19
(B 2 1 a30
(B 2 4 T1
(B 2 5 a22
(B 2 6 a23
(B 2 7 a24
(B 2 8 a25
(B 2 9 a26
(B 2 10 a27
(B 2 12 T2
(B 2 13 a29
(X 2))))))))))))
(B 8 13 a136
(X 8))))))))))))
(B 12 2 a137
(B 12 3 T7
(B 12 4 a347
(B 12 7 a348
(B 12 8 a349
(B 12 9 a350
(B 12 10 a351
(B 12 11 a352
(B 12 13 a353
(X 12))))))))))))

theorem T0_ok : chk N0 14 6 12 T0 G0 [] = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29164_aux

open PEqualNP.Outside.L_lib_29164_aux in
theorem PEqualNP.Outside.L_lib_29164 : (
  let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hlt : ∀ e ∈ G0, e.1 < 14 ∧ e.2 ∈ N.getD e.1 [] := by decide
  have hG : ∀ e ∈ G0, e.2 ∈ M.getD e.1 [] := by
    intro e he
    exact (hM e.1 (hlt e he).1).1 _ (hlt e he).2
  exact sound N0 M 14 6 12 (fun v hv => (hM v hv).2) T0 G0 [] T0_ok hG (by simp)
