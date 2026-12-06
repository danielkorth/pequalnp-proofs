import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_726_aux

open PEqualNP.CircuitLowerBounds

def W (G : List Gate) (x : List Bool) : List Bool := (Circuit.mk G 0).wires x

def V (G : List Gate) (x : List Bool) (i : ℕ) : Bool := (W G x).getD i false

theorem W_snoc (G : List Gate) (g : Gate) (x : List Bool) :
    W (G ++ [g]) x = W G x ++ [g.op.eval (g.inputs.map (V G x))] := by
  show List.foldl _ x (G ++ [g]) = _
  rw [List.foldl_append]; rfl

theorem W_length (G : List Gate) (x : List Bool) : (W G x).length = x.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih => simp [W_snoc, ih]; omega

theorem W_prefix (G H : List Gate) (x : List Bool) : W G x <+: W (G ++ H) x := by
  induction H using List.reverseRecOn with
  | nil => simp
  | append_singleton H g ih =>
    rw [← List.append_assoc, W_snoc]
    exact ih.trans (List.prefix_append _ _)

theorem V_stable (G H : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + G.length) :
    V (G ++ H) x i = V G x i := by
  obtain ⟨t, ht⟩ := W_prefix G H x
  unfold V; rw [← ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hi)]

theorem V_input (G : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    V G x i = x.getD i false := by
  have := V_stable [] G x i (by simpa using hi)
  simp only [List.nil_append] at this
  rw [this]; rfl

theorem V_new (G : List Gate) (g : Gate) (x : List Bool) :
    V (G ++ [g]) x (x.length + G.length) = g.op.eval (g.inputs.map (V G x)) := by
  unfold V; rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length]), W_length, Nat.sub_self]
  rfl

def Ok (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

def chain (n : ℕ) (op : GateOp) : List Gate → ℕ → List ℕ → List Gate × ℕ
  | G, p, [] => (G, p)
  | G, p, w :: ws => chain n op (G ++ [⟨op, [p, w]⟩]) (n + G.length) ws

theorem chain_spec (x : List Bool) (n : ℕ) (hn : x.length = n) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (f : Bool → Bool → Bool)
    (hf : ∀ a b, op.eval [a, b] = f a b) :
    ∀ (ws : List ℕ) (G : List Gate) (p : ℕ), p < n + G.length → (∀ w ∈ ws, w < n) →
    ∃ H, (chain n op G p ws).1 = G ++ H ∧ H.length = ws.length ∧ (∀ g ∈ H, Ok g) ∧
      (chain n op G p ws).2 < n + (chain n op G p ws).1.length ∧
      V (chain n op G p ws).1 x (chain n op G p ws).2 =
        ws.foldl (fun a w => f a (x.getD w false)) (V G x p) := by
  intro ws
  induction ws with
  | nil =>
    intro G p hp _
    exact ⟨[], by simp [chain], rfl, by simp, by simpa [chain] using hp, by simp [chain]⟩
  | cons w ws ih =>
    intro G p hp hw
    have hw0 : w < n := hw w (by simp)
    obtain ⟨H, h1, h2, h3, h4, h5⟩ := ih (G ++ [⟨op, [p, w]⟩]) (n + G.length) (by simp)
      (fun w' hw' => hw w' (by simp [hw']))
    refine ⟨⟨op, [p, w]⟩ :: H, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [chain]; rw [h1]; simp
    · simp [h2]
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨hop, by simp⟩
      · exact h3 g hg
    · simpa only [chain] using h4
    · simp only [chain]; rw [h5, List.foldl_cons]; congr 1
      have := V_new G ⟨op, [p, w]⟩ x
      rw [hn] at this; rw [this]; simp only [List.map]; rw [hf, V_input G x w (by omega)]

theorem foldl_and (g : ℕ → Bool) : ∀ (l : List ℕ) (b : Bool),
    l.foldl (fun a w => a && g w) b = (b && l.all g) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons w l ih => intro b; simp [ih, Bool.and_assoc]

def cliqueLoop (n : ℕ) : List Gate → ℕ → ℕ → List (List ℕ) → List Gate × ℕ
  | G, acc, _, [] => (G, acc)
  | G, acc, tw, es :: rest =>
    cliqueLoop n ((chain n GateOp.and G tw es).1 ++
        [⟨GateOp.or, [acc, (chain n GateOp.and G tw es).2]⟩])
      (n + (chain n GateOp.and G tw es).1.length) tw rest

theorem cliqueLoop_spec (x : List Bool) (n : ℕ) (hn : x.length = n) :
    ∀ (L : List (List ℕ)) (G : List Gate) (acc tw : ℕ), acc < n + G.length → tw < n + G.length →
    V G x tw = true → (∀ es ∈ L, ∀ w ∈ es, w < n) →
    ∃ H, (cliqueLoop n G acc tw L).1 = G ++ H ∧ H.length = (L.map (fun es => es.length + 1)).sum ∧
      (∀ g ∈ H, Ok g) ∧ (cliqueLoop n G acc tw L).2 < n + (cliqueLoop n G acc tw L).1.length ∧
      V (cliqueLoop n G acc tw L).1 x (cliqueLoop n G acc tw L).2 =
        (V G x acc || L.any (fun es => es.all (fun w => x.getD w false))) := by
  intro L
  induction L with
  | nil =>
    intro G acc tw hacc _ _ _
    exact ⟨[], by simp [cliqueLoop], by simp, by simp, by simpa [cliqueLoop] using hacc,
      by simp [cliqueLoop]⟩
  | cons es rest ih =>
    intro G acc tw hacc htw htv hL
    obtain ⟨H1, e1, l1, o1, b1, v1⟩ := chain_spec x n hn GateOp.and (Or.inl rfl) (· && ·)
      (by intro a b; simp [GateOp.eval]) es G tw htw (hL es (by simp))
    simp only [cliqueLoop]
    generalize chain n GateOp.and G tw es = c at e1 l1 o1 b1 v1 ⊢
    have hG1len : c.1.length = G.length + es.length := by rw [e1]; simp [l1]
    have hacc1 : V c.1 x acc = V G x acc := by rw [e1]; exact V_stable _ _ _ _ (by omega)
    have htw2 : V (c.1 ++ [⟨GateOp.or, [acc, c.2]⟩]) x tw = true := by
      rw [V_stable _ _ _ _ (by omega), e1, V_stable _ _ _ _ (by omega), htv]
    have hnew : V (c.1 ++ [⟨GateOp.or, [acc, c.2]⟩]) x (n + c.1.length) =
        (V G x acc || es.all (fun w => x.getD w false)) := by
      have := V_new c.1 ⟨GateOp.or, [acc, c.2]⟩ x
      rw [hn] at this; rw [this]
      simp [GateOp.eval, hacc1, v1, foldl_and, htv]
    obtain ⟨H2, e2, l2, o2, b2, v2⟩ := ih (c.1 ++ [⟨GateOp.or, [acc, c.2]⟩]) (n + c.1.length) tw
      (by simp) (by simp; omega) htw2 (fun es' h => hL es' (by simp [h]))
    refine ⟨H1 ++ [⟨GateOp.or, [acc, c.2]⟩] ++ H2, ?_, ?_, ?_, b2, ?_⟩
    · rw [e2, e1]; simp
    · simp [l1, l2]; omega
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | rfl) | hg
      · exact o1 g hg
      · exact ⟨Or.inr rfl, by simp⟩
      · exact o2 g hg
    · rw [v2, hnew]; simp [Bool.or_assoc]

def stepAux (n xi : ℕ) : List Gate → ℕ → List ℕ → List Gate × List ℕ
  | G, _, [] => (G, [])
  | G, p, c :: cs =>
    ((stepAux n xi (G ++ [⟨GateOp.and, [xi, p]⟩] ++ [⟨GateOp.or, [c, n + G.length]⟩]) c cs).1,
     (n + G.length + 1) ::
       (stepAux n xi (G ++ [⟨GateOp.and, [xi, p]⟩] ++ [⟨GateOp.or, [c, n + G.length]⟩]) c cs).2)

def stepSem (xv : Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | p, b :: bs => (b || (xv && p)) :: stepSem xv b bs

theorem stepAux_spec (x : List Bool) (n xi : ℕ) (hn : x.length = n) (hxi : xi < n) :
    ∀ (cs : List ℕ) (G : List Gate) (p : ℕ), p < n + G.length → (∀ c ∈ cs, c < n + G.length) →
    ∃ H, (stepAux n xi G p cs).1 = G ++ H ∧ H.length = 2 * cs.length ∧ (∀ g ∈ H, Ok g) ∧
      (∀ o ∈ (stepAux n xi G p cs).2, o < n + (stepAux n xi G p cs).1.length) ∧
      (stepAux n xi G p cs).2.map (V (stepAux n xi G p cs).1 x) =
        stepSem (x.getD xi false) (V G x p) (cs.map (V G x)) := by
  intro cs
  induction cs with
  | nil =>
    intro G p _ _
    exact ⟨[], by simp [stepAux], by simp, by simp, by simp [stepAux], by simp [stepAux, stepSem]⟩
  | cons c cs ih =>
    intro G p hp hc
    have hc0 : c < n + G.length := hc c (by simp)
    obtain ⟨H, e, l, ok, bnd, vals⟩ := ih (G ++ [⟨GateOp.and, [xi, p]⟩] ++
      [⟨GateOp.or, [c, n + G.length]⟩]) c (by simp; omega)
      (fun c' h => by have := hc c' (by simp [h]); simp; omega)
    simp only [stepAux]
    generalize stepAux n xi (G ++ [⟨GateOp.and, [xi, p]⟩] ++
      [⟨GateOp.or, [c, n + G.length]⟩]) c cs = r at e l ok bnd vals ⊢
    have hrlen : r.1.length = G.length + 2 + H.length := by rw [e]; simp; omega
    refine ⟨⟨GateOp.and, [xi, p]⟩ :: ⟨GateOp.or, [c, n + G.length]⟩ :: H, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e]; simp
    · simp [l]; omega
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, by simp⟩
      · exact ok g hg
    · intro o ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · omega
      · exact bnd o ho
    ·
      have hstab : ∀ i, i < n + G.length →
          V (G ++ [⟨GateOp.and, [xi, p]⟩] ++ [⟨GateOp.or, [c, n + G.length]⟩]) x i = V G x i := by
        intro i hi
        rw [V_stable _ _ _ _ (by simp; omega), V_stable _ _ _ _ (by omega)]
      have hmid : V (G ++ [⟨GateOp.and, [xi, p]⟩]) x (n + G.length) =
          (x.getD xi false && V G x p) := by
        have := V_new G ⟨GateOp.and, [xi, p]⟩ x
        rw [hn] at this; rw [this]
        simp [GateOp.eval, V_input G x xi (by omega)]
      have htop : V r.1 x (n + G.length + 1) = (V G x c || (x.getD xi false && V G x p)) := by
        rw [e, V_stable _ _ _ _ (by simp; omega)]
        have := V_new (G ++ [⟨GateOp.and, [xi, p]⟩]) ⟨GateOp.or, [c, n + G.length]⟩ x
        simp only [List.length_append, List.length_singleton, hn] at this
        rw [show n + G.length + 1 = n + (G.length + 1) by omega, this]
        simp [GateOp.eval, hmid, V_stable G [⟨GateOp.and, [xi, p]⟩] x c (by omega)]
      rw [List.map_cons, htop, vals, hstab c hc0, List.map_cons, stepSem]
      congr 2
      apply List.map_congr_left
      intro c' hc'
      exact hstab c' (hc c' (by simp [hc']))

def step (n xi : ℕ) : List Gate → List ℕ → List Gate × List ℕ
  | G, [] => (G, [])
  | G, c0 :: cs => ((stepAux n xi G c0 cs).1, c0 :: (stepAux n xi G c0 cs).2)

def vec (m c : ℕ) : List Bool := (List.range' 0 (m + 2)).map (fun j => decide (j ≤ c))

theorem stepSem_range (xv : Bool) (c : ℕ) : ∀ (L s : ℕ),
    stepSem xv (decide (s ≤ c)) ((List.range' (s + 1) L).map (fun j => decide (j ≤ c))) =
      (List.range' (s + 1) L).map (fun j => decide (j ≤ c + xv.toNat)) := by
  intro L
  induction L with
  | zero => intro s; simp [stepSem]
  | succ L ih =>
    intro s
    rw [List.range'_succ, List.map_cons, List.map_cons, stepSem, ih (s + 1)]
    congr 1
    (cases xv <;> simp); omega

theorem step_spec (x : List Bool) (n m xi c : ℕ) (hn : x.length = n) (hxi : xi < n)
    (G : List Gate) (col : List ℕ) (hb : ∀ o ∈ col, o < n + G.length)
    (hv : col.map (V G x) = vec m c) :
    ∃ H, (step n xi G col).1 = G ++ H ∧ H.length = 2 * (m + 1) ∧ (∀ g ∈ H, Ok g) ∧
      (∀ o ∈ (step n xi G col).2, o < n + (step n xi G col).1.length) ∧
      (step n xi G col).2.map (V (step n xi G col).1 x) = vec m (c + (x.getD xi false).toNat) := by
  cases col with
  | nil => simp [vec] at hv
  | cons c0 cs =>
    rw [vec, List.range'_succ, List.map_cons, List.map_cons] at hv
    obtain ⟨h0, hcs⟩ := List.cons.inj hv
    have hcslen : cs.length = m + 1 := by simpa using congrArg List.length hcs
    have hc0 : c0 < n + G.length := hb c0 (by simp)
    obtain ⟨H, e, l, ok, bnd, vals⟩ := stepAux_spec x n xi hn hxi cs G c0 hc0
      (fun c' h => hb c' (by simp [h]))
    simp only [step]
    refine ⟨H, e, by rw [l, hcslen], ok, ?_, ?_⟩
    · intro o ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · rw [e]; simp; omega
      · exact bnd o ho
    · rw [List.map_cons, vals, e, V_stable _ _ _ _ (by omega), hcs, h0]
      have := stepSem_range (x.getD xi false) c (m + 1) 0
      simp only [Nat.zero_add] at this
      rw [this, vec, show List.range' 0 (m + 2) = 0 :: List.range' 1 (m + 1) from rfl,
        List.map_cons]
      simp

def thrLoop (n : ℕ) : List Gate → List ℕ → List ℕ → List Gate × List ℕ
  | G, col, [] => (G, col)
  | G, col, i :: is => thrLoop n (step n i G col).1 (step n i G col).2 is

theorem thrLoop_spec (x : List Bool) (n m : ℕ) (hn : x.length = n) :
    ∀ (is : List ℕ) (G : List Gate) (col : List ℕ) (c : ℕ), (∀ i ∈ is, i < n) →
    (∀ o ∈ col, o < n + G.length) → col.map (V G x) = vec m c →
    ∃ H, (thrLoop n G col is).1 = G ++ H ∧ H.length = 2 * (m + 1) * is.length ∧
      (∀ g ∈ H, Ok g) ∧ (∀ o ∈ (thrLoop n G col is).2, o < n + (thrLoop n G col is).1.length) ∧
      (thrLoop n G col is).2.map (V (thrLoop n G col is).1 x) =
        vec m (c + (is.map (fun i => x.getD i false)).count true) := by
  intro is
  induction is with
  | nil =>
    intro G col c _ hb hv
    exact ⟨[], by simp [thrLoop], by simp, by simp, by simpa [thrLoop] using hb,
      by simpa [thrLoop] using hv⟩
  | cons i is ih =>
    intro G col c hi hb hv
    obtain ⟨H1, e1, l1, o1, b1, v1⟩ := step_spec x n m i c hn (hi i (by simp)) G col hb hv
    obtain ⟨H2, e2, l2, o2, b2, v2⟩ := ih (step n i G col).1 (step n i G col).2 _
      (fun j h => hi j (by simp [h])) b1 v1
    simp only [thrLoop]
    refine ⟨H1 ++ H2, by rw [e2, e1, List.append_assoc], ?_, ?_, b2, ?_⟩
    · simp [l1, l2]; ring
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact o1 g hg
      · exact o2 g hg
    · rw [v2]; congr 1
      rw [List.map_cons, List.count_cons]
      generalize x.getD i false = b
      (cases b <;> simp); omega

def G0 : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]

def col0 (n m : ℕ) : List ℕ := n :: List.replicate (m + 1) (n + 1)

def thrPart (n m : ℕ) : List Gate × List ℕ := thrLoop n G0 (col0 n m) (List.range n)

theorem W_G0 (x : List Bool) : W G0 x = x ++ [true, false] := by
  simp [W, Circuit.wires, G0, GateOp.eval]

theorem V_G0_t (x : List Bool) : V G0 x x.length = true := by
  simp [V, W_G0]

theorem V_G0_f (x : List Bool) : V G0 x (x.length + 1) = false := by
  simp [V, W_G0]

theorem map_range_getD (x : List Bool) : (List.range x.length).map (fun i => x.getD i false) = x := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem thr_facts (n m : ℕ) (x : List Bool) (hx : x.length = n) :
    ∃ H, (thrPart n m).1 = G0 ++ H ∧ H.length = 2 * (m + 1) * n ∧ (∀ g ∈ H, Ok g) ∧
      (∀ o ∈ (thrPart n m).2, o < n + (thrPart n m).1.length) ∧
      (thrPart n m).2.map (V (thrPart n m).1 x) = vec m (x.count true) := by
  have hv0 : (col0 n m).map (V G0 x) = vec m 0 := by
    rw [col0, vec, List.range'_succ, List.map_cons, List.map_cons, List.map_replicate, ← hx,
      V_G0_t, V_G0_f]
    simp only [Nat.zero_le, decide_true, Nat.zero_add, List.cons.injEq, true_and]
    symm
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range'] at hb
    obtain ⟨a, ⟨k, hk, rfl⟩, rfl⟩ := hb
    simp
  obtain ⟨H, e, l, o, b, v⟩ := thrLoop_spec x n m hx (List.range n) G0 (col0 n m) 0
    (fun i h => by simpa using h)
    (fun o h => by simp [col0, G0] at h ⊢; omega) hv0
  refine ⟨H, e, by rw [l, List.length_range], o, b, ?_⟩
  rw [thrPart, v, ← hx, map_range_getD, Nat.zero_add]

noncomputable def edges (v : ℕ) (S : Finset (Fin v)) : List ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2)).toList.map
    (fun p => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ))

noncomputable def sets (v k : ℕ) : List (List ℕ) :=
  ((Finset.univ : Finset (Fin v)).powersetCard k).toList.map (edges v)

theorem idx_lt (i j v : ℕ) (hij : i < j) (hjv : j < v) :
    j * (j - 1) / 2 + i < v * (v - 1) / 2 := by
  have h1 : j * (j - 1) + j * 2 = (j + 1) * j := by
    cases j with
    | zero => simp
    | succ j => simp; ring
  have h2 : (j + 1) * j ≤ v * (v - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (j * (j - 1) + j * 2) / 2 ≤ v * (v - 1) / 2 := by
    rw [h1]; exact Nat.div_le_div_right h2
  rw [Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)] at h3
  omega

theorem sets_leaves (v k : ℕ) : ∀ es ∈ sets v k, ∀ w ∈ es, w < v * (v - 1) / 2 := by
  intro es hes w hw
  simp only [sets, List.mem_map] at hes
  obtain ⟨S, _, rfl⟩ := hes
  simp only [edges, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hw
  obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hw
  exact idx_lt _ _ _ hp p.2.isLt

theorem sets_len (v k : ℕ) : ∀ es ∈ sets v k, es.length = k * (k - 1) / 2 := by
  intro es hes
  simp only [sets, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hes
  obtain ⟨S, ⟨_, hS⟩, rfl⟩ := hes
  rw [edges, List.length_map, Finset.length_toList, Finset.card_product_filter_lt, hS,
    Nat.choose_two_right]

theorem sets_length (v k : ℕ) : (sets v k).length = v.choose k := by
  simp [sets]

theorem sets_sem (v k : ℕ) (xs : List Bool) :
    (sets v k).any (fun es => es.all (fun w => xs.getD w false)) = true ↔
      ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  simp only [sets, edges, List.any_map, List.any_eq_true, Finset.mem_toList,
    Finset.mem_powersetCard, Function.comp, List.all_map, List.all_eq_true, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro ⟨S, ⟨_, hS⟩, h⟩
    exact ⟨S, hS, fun i hi j hj hij => h (i, j) ⟨⟨hi, hj⟩, hij⟩⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨S, ⟨Finset.subset_univ _, hS⟩, fun p hp => h p.1 hp.1.1 p.2 hp.1.2 hp.2⟩

noncomputable def cliPart (v k m : ℕ) : List Gate × ℕ :=
  cliqueLoop (v * (v - 1) / 2) (thrPart (v * (v - 1) / 2) m).1 (v * (v - 1) / 2 + 1)
    (v * (v - 1) / 2) (sets v k)

def mkC (n m : ℕ) (T : List Gate × List ℕ) (Q : List Gate × ℕ) : Circuit :=
  ⟨Q.1 ++ [⟨GateOp.and, [T.2.getD m 0, Q.2]⟩] ++ [⟨GateOp.or, [T.2.getD (m + 1) 0, n + Q.1.length]⟩],
    n + Q.1.length + 1⟩

noncomputable def theC (v k m : ℕ) : Circuit :=
  mkC (v * (v - 1) / 2) m (thrPart (v * (v - 1) / 2) m) (cliPart v k m)

theorem all_facts (v k m : ℕ) (x : List Bool) (hx : x.length = v * (v - 1) / 2) :
    ∃ H1 H2, (thrPart (v * (v - 1) / 2) m).1 = G0 ++ H1 ∧ H1.length = 2 * (m + 1) * (v * (v - 1) / 2) ∧
      (∀ g ∈ H1, Ok g) ∧
      (∀ o ∈ (thrPart (v * (v - 1) / 2) m).2, o < v * (v - 1) / 2 + (thrPart (v * (v - 1) / 2) m).1.length) ∧
      (thrPart (v * (v - 1) / 2) m).2.map (V (thrPart (v * (v - 1) / 2) m).1 x) = vec m (x.count true) ∧
      (cliPart v k m).1 = (thrPart (v * (v - 1) / 2) m).1 ++ H2 ∧
      H2.length = v.choose k * (k * (k - 1) / 2 + 1) ∧ (∀ g ∈ H2, Ok g) ∧
      (cliPart v k m).2 < v * (v - 1) / 2 + (cliPart v k m).1.length ∧
      V (cliPart v k m).1 x (cliPart v k m).2 =
        (sets v k).any (fun es => es.all (fun w => x.getD w false)) := by
  obtain ⟨H1, e1, l1, o1, b1, v1⟩ := thr_facts (v * (v - 1) / 2) m x hx
  have hlen : (thrPart (v * (v - 1) / 2) m).1.length = 2 + H1.length := by rw [e1]; simp [G0]; omega
  have htw : V (thrPart (v * (v - 1) / 2) m).1 x (v * (v - 1) / 2) = true := by
    rw [e1, V_stable _ _ _ _ (by simp [G0, hx]), ← hx, V_G0_t]
  have hfw : V (thrPart (v * (v - 1) / 2) m).1 x (v * (v - 1) / 2 + 1) = false := by
    rw [e1, V_stable _ _ _ _ (by simp [G0, hx]), ← hx, V_G0_f]
  obtain ⟨H2, e2, l2, o2, b2, v2⟩ := cliqueLoop_spec x (v * (v - 1) / 2) hx (sets v k)
    (thrPart (v * (v - 1) / 2) m).1 (v * (v - 1) / 2 + 1) (v * (v - 1) / 2) (by omega) (by omega)
    htw (sets_leaves v k)
  refine ⟨H1, H2, e1, l1, o1, b1, v1, e2, ?_, o2, b2, ?_⟩
  · rw [l2, ← sets_length v k]
    have : (sets v k).map (fun es => es.length + 1) =
        List.replicate (sets v k).length (k * (k - 1) / 2 + 1) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨es, hes, rfl⟩ := hb
      rw [sets_len v k es hes]
    rw [this, List.sum_replicate, smul_eq_mul]
  · rw [cliPart, v2, hfw, Bool.false_or]

theorem eval_theC (v k m : ℕ) (x : List Bool) (hx : x.length = v * (v - 1) / 2) :
    (theC v k m).eval x = (decide (m + 1 ≤ x.count true) ||
      (decide (m ≤ x.count true) && (sets v k).any (fun es => es.all (fun w => x.getD w false)))) := by
  obtain ⟨H1, H2, e1, l1, o1, b1, v1, e2, l2, o2, b2, v2⟩ := all_facts v k m x hx
  unfold theC
  generalize hn : v * (v - 1) / 2 = n at *
  generalize thrPart n m = T at *
  generalize cliPart v k m = Q at *
  have hTlen : T.2.length = m + 2 := by simpa [vec] using congrArg List.length v1
  have hcol : ∀ j, j < m + 2 → V Q.1 x (T.2.getD j 0) = decide (j ≤ x.count true) := by
    intro j hj
    have hb : T.2.getD j 0 < n + T.1.length := by
      apply b1
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    rw [e2, V_stable _ _ _ _ (by omega)]
    have := List.getD_map (l := T.2) (n := j) (d := 0) (V T.1 x)
    rw [← this, v1, vec, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  show V (Q.1 ++ [⟨GateOp.and, [T.2.getD m 0, Q.2]⟩] ++
    [⟨GateOp.or, [T.2.getD (m + 1) 0, n + Q.1.length]⟩]) x (n + Q.1.length + 1) = _
  have hQ1 : Q.1.length = T.1.length + H2.length := by rw [e2]; simp
  have hcolb : ∀ j, j < m + 2 → T.2.getD j 0 < n + Q.1.length := by
    intro j hj
    have := b1 (T.2.getD j 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    omega
  have hA := V_new Q.1 ⟨GateOp.and, [T.2.getD m 0, Q.2]⟩ x
  have hO := V_new (Q.1 ++ [⟨GateOp.and, [T.2.getD m 0, Q.2]⟩]) ⟨GateOp.or, [T.2.getD (m + 1) 0, n + Q.1.length]⟩ x
  simp only [List.length_append, List.length_singleton, hx] at hA hO
  rw [show n + Q.1.length + 1 = n + (Q.1.length + 1) by omega, hO]
  simp only [List.map_cons, List.map_nil]
  rw [hA, V_stable _ _ _ _ (by have := hcolb (m + 1) (by omega); omega),
    hcol (m + 1) (by omega)]
  simp only [List.map_cons, List.map_nil]
  rw [hcol m (by omega), v2]
  simp [GateOp.eval]

end PEqualNP.Outside.L_clb_726_aux

open PEqualNP.Outside.L_clb_726_aux in
theorem PEqualNP.Outside.L_clb_726 : (
  ∀ (v k m : ℕ), ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ v.choose k * (k * (k - 1) / 2 + 1) + 2 * (v * (v - 1) / 2) * (m + 1) + 4 ∧
    ∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < m then False else if m < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))
  ) := by
  intro v k m
  obtain ⟨H1, H2, e1, l1, o1, b1, v1, e2, l2, o2, b2, v2⟩ :=
    all_facts v k m (List.replicate (v * (v - 1) / 2) false) (by simp)
  refine ⟨theC v k m, ?_, ?_, ?_⟩
  · intro g hg
    have hok : Ok g := by
      simp only [theC, mkC, e2, e1, List.mem_append, List.mem_singleton] at hg
      rcases hg with (((hg | hg) | hg) | rfl) | rfl
      · simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr rfl, by simp⟩
      · exact o1 g hg
      · exact o2 g hg
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, by simp⟩
    rcases hok with ⟨h | h, hl⟩
    · exact ⟨by simp [h], hl⟩
    · exact ⟨by simp [h], hl⟩
  · show (theC v k m).gates.length ≤ _
    simp only [theC, mkC, List.length_append, e2, e1, l1, l2, G0, List.length_cons,
      List.length_nil]
    apply le_of_eq
    ring
  · intro x
    rw [eval_theC v k m _ (by simp), List.count_ofFn]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [sets_sem]
    split_ifs with h1 h2
    · constructor
      · rintro (h | ⟨h, _⟩) <;> omega
      · intro h; exact h.elim
    · exact ⟨fun _ => trivial, fun _ => Or.inl (by omega)⟩
    · constructor
      · rintro (h | ⟨_, h⟩)
        · omega
        · exact h
      · intro h; exact Or.inr ⟨by omega, h⟩
