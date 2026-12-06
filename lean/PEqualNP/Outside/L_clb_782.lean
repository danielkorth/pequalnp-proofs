import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_782_aux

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
    ∀ (ws : List ℕ) (G : List Gate) (p : ℕ), p < n + G.length → (∀ w ∈ ws, w < n + G.length) →
    ∃ H, (chain n op G p ws).1 = G ++ H ∧ H.length = ws.length ∧ (∀ g ∈ H, Ok g) ∧
      (chain n op G p ws).2 < n + (chain n op G p ws).1.length ∧
      V (chain n op G p ws).1 x (chain n op G p ws).2 =
        (ws.map (V G x)).foldl f (V G x p) := by
  intro ws
  induction ws with
  | nil =>
    intro G p hp _
    exact ⟨[], by simp [chain], rfl, by simp, by simpa [chain] using hp, by simp [chain]⟩
  | cons w ws ih =>
    intro G p hp hw
    have hw0 : w < n + G.length := hw w (by simp)
    obtain ⟨H, h1, h2, h3, h4, h5⟩ := ih (G ++ [⟨op, [p, w]⟩]) (n + G.length) (by simp)
      (fun w' hw' => by have := hw w' (by simp [hw']); simp; omega)
    refine ⟨⟨op, [p, w]⟩ :: H, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [chain]; rw [h1]; simp
    · simp [h2]
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨hop, by simp⟩
      · exact h3 g hg
    · simpa only [chain] using h4
    · simp only [chain]; rw [h5, List.map_cons, List.foldl_cons]
      have hst : ∀ i, i < n + G.length → V (G ++ [⟨op, [p, w]⟩]) x i = V G x i :=
        fun i hi => V_stable _ _ _ _ (by omega)
      have := V_new G ⟨op, [p, w]⟩ x
      rw [hn] at this
      rw [this, List.map_congr_left (fun w' hw' => hst w' (hw w' (by simp [hw'])))]
      simp only [List.map]; rw [hf]

def stepAux (n xi : ℕ) : List Gate → ℕ → List ℕ → List Gate × List ℕ
  | G, _, [] => (G, [])
  | G, p, c :: cs =>
    ((stepAux n xi (G ++ [⟨GateOp.and, [xi, p]⟩] ++ [⟨GateOp.or, [c, n + G.length]⟩]) c cs).1,
     (n + G.length + 1) ::
       (stepAux n xi (G ++ [⟨GateOp.and, [xi, p]⟩] ++ [⟨GateOp.or, [c, n + G.length]⟩]) c cs).2)

def stepSem (xv : Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | p, b :: bs => (b || (xv && p)) :: stepSem xv b bs

theorem stepAux_spec (x : List Bool) (n xi : ℕ) (hn : x.length = n) :
    ∀ (cs : List ℕ) (G : List Gate) (p : ℕ), xi < n + G.length → p < n + G.length →
    (∀ c ∈ cs, c < n + G.length) →
    ∃ H, (stepAux n xi G p cs).1 = G ++ H ∧ H.length = 2 * cs.length ∧ (∀ g ∈ H, Ok g) ∧
      (∀ o ∈ (stepAux n xi G p cs).2, o < n + (stepAux n xi G p cs).1.length) ∧
      (stepAux n xi G p cs).2.map (V (stepAux n xi G p cs).1 x) =
        stepSem (V G x xi) (V G x p) (cs.map (V G x)) := by
  intro cs
  induction cs with
  | nil =>
    intro G p _ _ _
    exact ⟨[], by simp [stepAux], by simp, by simp, by simp [stepAux], by simp [stepAux, stepSem]⟩
  | cons c cs ih =>
    intro G p hxi hp hc
    have hc0 : c < n + G.length := hc c (by simp)
    obtain ⟨H, e, l, ok, bnd, vals⟩ := ih (G ++ [⟨GateOp.and, [xi, p]⟩] ++
      [⟨GateOp.or, [c, n + G.length]⟩]) c (by simp; omega) (by simp; omega)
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
          (V G x xi && V G x p) := by
        have := V_new G ⟨GateOp.and, [xi, p]⟩ x
        rw [hn] at this; rw [this]
        simp [GateOp.eval]
      have htop : V r.1 x (n + G.length + 1) = (V G x c || (V G x xi && V G x p)) := by
        rw [e, V_stable _ _ _ _ (by simp; omega)]
        have := V_new (G ++ [⟨GateOp.and, [xi, p]⟩]) ⟨GateOp.or, [c, n + G.length]⟩ x
        simp only [List.length_append, List.length_singleton, hn] at this
        rw [show n + G.length + 1 = n + (G.length + 1) by omega, this]
        simp [GateOp.eval, hmid, V_stable G [⟨GateOp.and, [xi, p]⟩] x c (by omega)]
      rw [List.map_cons, htop, vals, hstab c hc0, hstab xi hxi, List.map_cons, stepSem]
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

theorem step_spec (x : List Bool) (n m xi c : ℕ) (hn : x.length = n)
    (G : List Gate) (hxi : xi < n + G.length) (col : List ℕ) (hb : ∀ o ∈ col, o < n + G.length)
    (hv : col.map (V G x) = vec m c) :
    ∃ H, (step n xi G col).1 = G ++ H ∧ H.length = 2 * (m + 1) ∧ (∀ g ∈ H, Ok g) ∧
      (∀ o ∈ (step n xi G col).2, o < n + (step n xi G col).1.length) ∧
      (step n xi G col).2.map (V (step n xi G col).1 x) = vec m (c + (V G x xi).toNat) := by
  cases col with
  | nil => simp [vec] at hv
  | cons c0 cs =>
    rw [vec, List.range'_succ, List.map_cons, List.map_cons] at hv
    obtain ⟨h0, hcs⟩ := List.cons.inj hv
    have hcslen : cs.length = m + 1 := by simpa using congrArg List.length hcs
    have hc0 : c0 < n + G.length := hb c0 (by simp)
    obtain ⟨H, e, l, ok, bnd, vals⟩ := stepAux_spec x n xi hn cs G c0 hxi hc0
      (fun c' h => hb c' (by simp [h]))
    simp only [step]
    refine ⟨H, e, by rw [l, hcslen], ok, ?_, ?_⟩
    · intro o ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · rw [e]; simp; omega
      · exact bnd o ho
    · rw [List.map_cons, vals, e, V_stable _ _ _ _ (by omega), hcs, h0]
      have := stepSem_range (V G x xi) c (m + 1) 0
      simp only [Nat.zero_add] at this
      rw [this, vec, show List.range' 0 (m + 2) = 0 :: List.range' 1 (m + 1) from rfl,
        List.map_cons]
      simp

def thrLoop (n : ℕ) : List Gate → List ℕ → List ℕ → List Gate × List ℕ
  | G, col, [] => (G, col)
  | G, col, i :: is => thrLoop n (step n i G col).1 (step n i G col).2 is

theorem thrLoop_spec (x : List Bool) (n m : ℕ) (hn : x.length = n) :
    ∀ (is : List ℕ) (G : List Gate) (col : List ℕ) (c : ℕ), (∀ i ∈ is, i < n + G.length) →
    (∀ o ∈ col, o < n + G.length) → col.map (V G x) = vec m c →
    ∃ H, (thrLoop n G col is).1 = G ++ H ∧ H.length = 2 * (m + 1) * is.length ∧
      (∀ g ∈ H, Ok g) ∧ (∀ o ∈ (thrLoop n G col is).2, o < n + (thrLoop n G col is).1.length) ∧
      (thrLoop n G col is).2.map (V (thrLoop n G col is).1 x) =
        vec m (c + (is.map (V G x)).count true) := by
  intro is
  induction is with
  | nil =>
    intro G col c _ hb hv
    exact ⟨[], by simp [thrLoop], by simp, by simp, by simpa [thrLoop] using hb,
      by simpa [thrLoop] using hv⟩
  | cons i is ih =>
    intro G col c hi hb hv
    obtain ⟨H1, e1, l1, o1, b1, v1⟩ := step_spec x n m i c hn G (hi i (by simp)) col hb hv
    obtain ⟨H2, e2, l2, o2, b2, v2⟩ := ih (step n i G col).1 (step n i G col).2 _
      (fun j h => by have := hi j (by simp [h]); rw [e1]; simp; omega) b1 v1
    simp only [thrLoop]
    refine ⟨H1 ++ H2, by rw [e2, e1, List.append_assoc], ?_, ?_, b2, ?_⟩
    · simp [l1, l2]; ring
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact o1 g hg
      · exact o2 g hg
    · rw [v2]; congr 1
      have hm : is.map (V (step n i G col).1 x) = is.map (V G x) := by
        apply List.map_congr_left
        intro j hj
        rw [e1, V_stable _ _ _ _ (by have := hi j (by simp [hj]); omega)]
      rw [hm, List.map_cons, List.count_cons]
      generalize V G x i = b
      (cases b <;> simp); omega


def Ext (G G' : List Gate) (L : ℕ) : Prop := ∃ H, G' = G ++ H ∧ H.length ≤ L ∧ ∀ g ∈ H, Ok g

theorem Ext.refl (G : List Gate) : Ext G G 0 := ⟨[], by simp, by simp, by simp⟩

theorem Ext.trans {G1 G2 G3 : List Gate} {L1 L2 : ℕ} (h1 : Ext G1 G2 L1) (h2 : Ext G2 G3 L2) :
    Ext G1 G3 (L1 + L2) := by
  obtain ⟨H1, rfl, l1, o1⟩ := h1
  obtain ⟨H2, rfl, l2, o2⟩ := h2
  refine ⟨H1 ++ H2, by simp, by simp; omega, ?_⟩
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact o1 g hg
  · exact o2 g hg

theorem Ext.mono {G G' : List Gate} {L L' : ℕ} (h : Ext G G' L) (hL : L ≤ L') : Ext G G' L' := by
  obtain ⟨H, e, l, o⟩ := h
  exact ⟨H, e, by omega, o⟩

def Means (n : ℕ) (G : List Gate) (w : ℕ) (f : List Bool → Bool) : Prop :=
  w < n + G.length ∧ ∀ x : List Bool, x.length = n → V G x w = f x

theorem Means.ext {n : ℕ} {G G' : List Gate} {w : ℕ} {f : List Bool → Bool} {L : ℕ}
    (h : Means n G w f) (hE : Ext G G' L) : Means n G' w f := by
  obtain ⟨hw, hv⟩ := h
  obtain ⟨H, rfl, _, _⟩ := hE
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rw [V_stable _ _ _ _ (by omega), hv x hx]

theorem Means.congr {n : ℕ} {G : List Gate} {w : ℕ} {f g : List Bool → Bool}
    (h : Means n G w f) (hfg : ∀ x, f x = g x) : Means n G w g :=
  ⟨h.1, fun x hx => by rw [h.2 x hx, hfg]⟩

theorem Means_input (n : ℕ) (G : List Gate) (i : ℕ) (hi : i < n) :
    Means n G i (fun x => x.getD i false) :=
  ⟨by omega, fun x hx => V_input G x i (by omega)⟩

def gate (n : ℕ) (op : GateOp) (G : List Gate) (a b : ℕ) : List Gate × ℕ :=
  (G ++ [⟨op, [a, b]⟩], n + G.length)

theorem gate_spec (n : ℕ) (G : List Gate) (a b : ℕ) (fa fb : List Bool → Bool)
    (ha : Means n G a fa) (hb : Means n G b fb) :
    Ext G (gate n GateOp.and G a b).1 1 ∧
      Means n (gate n GateOp.and G a b).1 (gate n GateOp.and G a b).2 (fun x => fa x && fb x) := by
  refine ⟨⟨[⟨GateOp.and, [a, b]⟩], rfl, by simp, ?_⟩, by simp [gate], fun x hx => ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨Or.inl rfl, by simp⟩
  · have := V_new G ⟨GateOp.and, [a, b]⟩ x
    rw [hx] at this
    simp only [gate]
    rw [this]
    simp [GateOp.eval, ha.2 x hx, hb.2 x hx]

theorem foldl_and' : ∀ (l : List Bool) (b : Bool), l.foldl (· && ·) b = (b && l.all id) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons w l ih => intro b; simp [ih, Bool.and_assoc]

theorem foldl_or' : ∀ (l : List Bool) (b : Bool), l.foldl (· || ·) b = (b || l.any id) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons w l ih => intro b; simp [ih, Bool.or_assoc]

theorem wires_lt {α : Type} (n : ℕ) (G : List Gate) (l : List α) (wf : α → ℕ)
    (F : α → List Bool → Bool) (hl : ∀ a ∈ l, Means n G (wf a) (F a)) :
    ∀ w ∈ l.map wf, w < n + G.length := by
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  exact (hl a ha).1

theorem wires_val {α : Type} (n : ℕ) (G : List Gate) (l : List α) (wf : α → ℕ)
    (F : α → List Bool → Bool) (hl : ∀ a ∈ l, Means n G (wf a) (F a)) (x : List Bool)
    (hx : x.length = n) : (l.map wf).map (V G x) = l.map (fun a => F a x) := by
  rw [List.map_map]
  exact List.map_congr_left (fun a ha => (hl a ha).2 x hx)

theorem chainAnd_spec {α : Type} (n : ℕ) (G : List Gate) (p : ℕ) (fp : List Bool → Bool)
    (l : List α) (wf : α → ℕ) (F : α → List Bool → Bool)
    (hp : Means n G p fp) (hl : ∀ a ∈ l, Means n G (wf a) (F a)) :
    Ext G (chain n GateOp.and G p (l.map wf)).1 l.length ∧
    Means n (chain n GateOp.and G p (l.map wf)).1 (chain n GateOp.and G p (l.map wf)).2
      (fun x => fp x && l.all (fun a => F a x)) := by
  have key := fun x hx => chain_spec x n hx GateOp.and (Or.inl rfl) (· && ·)
    (by intro a b; simp [GateOp.eval]) (l.map wf) G p hp.1 (wires_lt n G l wf F hl)
  obtain ⟨H, e, len, ok, bd, _⟩ := key (List.replicate n false) (by simp)
  refine ⟨⟨H, e, by simp [len], ok⟩, bd, fun x hx => ?_⟩
  obtain ⟨_, _, _, _, _, v⟩ := key x hx
  rw [v, wires_val n G l wf F hl x hx, foldl_and', hp.2 x hx]
  simp [List.all_map]

theorem chainOr_spec {α : Type} (n : ℕ) (G : List Gate) (p : ℕ) (fp : List Bool → Bool)
    (l : List α) (wf : α → ℕ) (F : α → List Bool → Bool)
    (hp : Means n G p fp) (hl : ∀ a ∈ l, Means n G (wf a) (F a)) :
    Ext G (chain n GateOp.or G p (l.map wf)).1 l.length ∧
    Means n (chain n GateOp.or G p (l.map wf)).1 (chain n GateOp.or G p (l.map wf)).2
      (fun x => fp x || l.any (fun a => F a x)) := by
  have key := fun x hx => chain_spec x n hx GateOp.or (Or.inr rfl) (· || ·)
    (by intro a b; simp [GateOp.eval]) (l.map wf) G p hp.1 (wires_lt n G l wf F hl)
  obtain ⟨H, e, len, ok, bd, _⟩ := key (List.replicate n false) (by simp)
  refine ⟨⟨H, e, by simp [len], ok⟩, bd, fun x hx => ?_⟩
  obtain ⟨_, _, _, _, _, v⟩ := key x hx
  rw [v, wires_val n G l wf F hl x hx, foldl_or', hp.2 x hx]
  simp [List.any_map]

def thrB (n M : ℕ) (G : List Gate) (tw fw : ℕ) (ws : List ℕ) : List Gate × List ℕ :=
  thrLoop n G (tw :: List.replicate (M + 1) fw) ws

theorem thrB_spec {α : Type} (n M : ℕ) (G : List Gate) (tw fw : ℕ) (l : List α) (wf : α → ℕ)
    (F : α → List Bool → Bool)
    (ht : Means n G tw (fun _ => true)) (hf : Means n G fw (fun _ => false))
    (hl : ∀ a ∈ l, Means n G (wf a) (F a)) :
    Ext G (thrB n M G tw fw (l.map wf)).1 (2 * (M + 1) * l.length) ∧
    ∀ j, j < M + 2 → Means n (thrB n M G tw fw (l.map wf)).1
      ((thrB n M G tw fw (l.map wf)).2.getD j 0)
      (fun x => decide (j ≤ (l.map (fun a => F a x)).count true)) := by
  have hcolb : ∀ o ∈ tw :: List.replicate (M + 1) fw, o < n + G.length := by
    intro o ho
    simp only [List.mem_cons, List.mem_replicate] at ho
    rcases ho with rfl | ⟨_, rfl⟩
    · exact ht.1
    · exact hf.1
  have hv0 : ∀ x : List Bool, x.length = n →
      (tw :: List.replicate (M + 1) fw).map (V G x) = vec M 0 := by
    intro x hx
    rw [vec, List.range'_succ, List.map_cons, List.map_cons, List.map_replicate, ht.2 x hx,
      hf.2 x hx]
    simp only [Nat.zero_le, decide_true, Nat.zero_add, List.cons.injEq, true_and]
    symm
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range'] at hb
    obtain ⟨a, ⟨k, hk, rfl⟩, rfl⟩ := hb
    simp
  have key := fun x hx => thrLoop_spec x n M hx (l.map wf) G _ 0 (wires_lt n G l wf F hl) hcolb
    (hv0 x hx)
  obtain ⟨H, e, len, ok, bd, v0⟩ := key (List.replicate n false) (by simp)
  simp only [thrB]
  refine ⟨⟨H, e, by simp [len], ok⟩, fun j hj => ?_⟩
  have hlen := congrArg List.length v0
  simp only [List.length_map, vec, List.length_range'] at hlen
  refine ⟨bd _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _),
    fun x hx => ?_⟩
  obtain ⟨_, _, _, _, _, v⟩ := key x hx
  have := List.getD_map (l := (thrLoop n G (tw :: List.replicate (M + 1) fw) (l.map wf)).2)
    (n := j) (d := 0) (V (thrLoop n G (tw :: List.replicate (M + 1) fw) (l.map wf)).1 x)
  rw [wires_val n G l wf F hl x hx] at v
  rw [← this, v, vec, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

def mapB {α : Type} (b : α → List Gate → List Gate × ℕ) : List Gate → List α → List Gate × List ℕ
  | G, [] => (G, [])
  | G, a :: l => ((mapB b (b a G).1 l).1, (b a G).2 :: (mapB b (b a G).1 l).2)

def look {α : Type} [DecidableEq α] (l : List α) (ws : List ℕ) (a : α) : ℕ :=
  ws.getD (l.idxOf a) 0

theorem mapB_spec0 {α : Type} (n : ℕ) (b : α → List Gate → List Gate × ℕ)
    (Pre : List Gate → Prop) (hPre : ∀ G G' L, Pre G → Ext G G' L → Pre G') (L : α → ℕ)
    (F : α → List Bool → Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∀ G, Pre G → Ext G (b a G).1 (L a) ∧
      Means n (b a G).1 (b a G).2 (F a)) →
    ∀ G, Pre G → Ext G (mapB b G l).1 (l.map L).sum ∧ (mapB b G l).2.length = l.length ∧
      ∀ j (hj : j < l.length), Means n (mapB b G l).1 ((mapB b G l).2.getD j 0) (F l[j]) := by
  intro l
  induction l with
  | nil =>
    intro _ G _
    exact ⟨by simpa [mapB] using Ext.refl G, by simp [mapB], fun j hj => by simp at hj⟩
  | cons a l ih =>
    intro hb G hG
    obtain ⟨e1, m1⟩ := hb a (by simp) G hG
    obtain ⟨e2, len2, m2⟩ := ih (fun a' ha' => hb a' (by simp [ha'])) (b a G).1
      (hPre _ _ _ hG e1)
    refine ⟨by simpa [mapB] using e1.trans e2, by simp [mapB, len2], ?_⟩
    intro j hj
    cases j with
    | zero => simpa [mapB] using m1.ext e2
    | succ j => simpa [mapB] using m2 j (by simpa using hj)

theorem mapB_spec {α : Type} [DecidableEq α] (n : ℕ) (b : α → List Gate → List Gate × ℕ)
    (Pre : List Gate → Prop) (hPre : ∀ G G' L, Pre G → Ext G G' L → Pre G') (L : α → ℕ)
    (F : α → List Bool → Bool) (l : List α)
    (hb : ∀ a ∈ l, ∀ G, Pre G → Ext G (b a G).1 (L a) ∧ Means n (b a G).1 (b a G).2 (F a))
    (G : List Gate) (hG : Pre G) :
    Ext G (mapB b G l).1 (l.map L).sum ∧
      ∀ a ∈ l, Means n (mapB b G l).1 (look l (mapB b G l).2 a) (F a) := by
  obtain ⟨e, _, m⟩ := mapB_spec0 n b Pre hPre L F l hb G hG
  refine ⟨e, fun a ha => ?_⟩
  have := m (l.idxOf a) (List.idxOf_lt_length_of_mem ha)
  simp only [List.getElem_idxOf] at this
  exact this

def G0 : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]

theorem W_G0 (x : List Bool) : W G0 x = x ++ [true, false] := by
  simp [W, Circuit.wires, G0, GateOp.eval]

def Cst (n : ℕ) (G : List Gate) : Prop :=
  Means n G n (fun _ => true) ∧ Means n G (n + 1) (fun _ => false)

theorem Cst.ext {n : ℕ} {G G' : List Gate} {L : ℕ} (h : Cst n G) (hE : Ext G G' L) : Cst n G' :=
  ⟨h.1.ext hE, h.2.ext hE⟩

theorem Cst_G0 (n : ℕ) : Cst n G0 := by
  refine ⟨⟨by simp [G0], fun x hx => ?_⟩, ⟨by simp [G0], fun x hx => ?_⟩⟩
  · rw [← hx]; simp [V, W_G0]
  · rw [← hx]; simp [V, W_G0]

def idx (u v : ℕ) : ℕ := v * (v - 1) / 2 + u

theorem idx_lt (i j v : ℕ) (hij : i < j) (hjv : j < v) : idx i j < v * (v - 1) / 2 := by
  unfold idx
  have h1 : j * (j - 1) + j * 2 = (j + 1) * j := by
    cases j with
    | zero => simp
    | succ j => simp; ring
  have h2 : (j + 1) * j ≤ v * (v - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (j * (j - 1) + j * 2) / 2 ≤ v * (v - 1) / 2 := by
    rw [h1]; exact Nat.div_le_div_right h2
  rw [Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)] at h3
  omega

def ewire (n u v : ℕ) : ℕ := if u < v then idx u v else if v < u then idx v u else n + 1

def adj (x : List Bool) (u v : ℕ) : Bool :=
  decide ((u < v ∧ x.getD (idx u v) false = true) ∨ (v < u ∧ x.getD (idx v u) false = true))

theorem ewire_spec (N n : ℕ) (hn : n = N * (N - 1) / 2) (G : List Gate) (hc : Cst n G)
    (u v : ℕ) (hu : u < N) (hv : v < N) :
    Means n G (ewire n u v) (fun x => adj x u v) := by
  unfold ewire
  split_ifs with h1 h2
  · have := Means_input n G (idx u v) (by rw [hn]; exact idx_lt u v N h1 hv)
    refine ⟨this.1, fun x hx => ?_⟩
    rw [this.2 x hx]
    simp [adj, h1, Nat.lt_asymm h1]
  · have := Means_input n G (idx v u) (by rw [hn]; exact idx_lt v u N h2 hu)
    refine ⟨this.1, fun x hx => ?_⟩
    rw [this.2 x hx]
    simp [adj, h2, Nat.lt_asymm h2]
  · refine ⟨hc.2.1, fun x hx => ?_⟩
    rw [hc.2.2 x hx]
    simp [adj, h1, h2]

def highB (n N k : ℕ) (v : Fin N) (G : List Gate) : List Gate × ℕ :=
  ((thrB n (k - 1) G n (n + 1) ((List.finRange N).map (fun u : Fin N => ewire n (u : ℕ) (v : ℕ)))).1,
   (thrB n (k - 1) G n (n + 1) ((List.finRange N).map (fun u : Fin N => ewire n (u : ℕ) (v : ℕ)))).2.getD (k - 1) 0)

def highF (N k : ℕ) (v : Fin N) (x : List Bool) : Bool :=
  decide (k - 1 ≤ ((List.finRange N).map (fun u : Fin N => adj x u v)).count true)

theorem highB_spec (N n k : ℕ) (hn : n = N * (N - 1) / 2) (v : Fin N) (G : List Gate)
    (hc : Cst n G) :
    Ext G (highB n N k v G).1 (2 * (k - 1 + 1) * N) ∧
      Means n (highB n N k v G).1 (highB n N k v G).2 (highF N k v) := by
  have := thrB_spec n (k - 1) G n (n + 1) (List.finRange N) (fun u => ewire n u v)
    (fun u x => adj x u v) hc.1 hc.2 (fun u _ => ewire_spec N n hn G hc u v u.2 v.2)
  unfold highB
  exact ⟨by simpa using this.1, this.2 (k - 1) (by omega)⟩

def epB (n N : ℕ) (hw : Fin N → ℕ) (p : Fin N × Fin N) (G : List Gate) : List Gate × ℕ :=
  gate n GateOp.and (gate n GateOp.and G (idx p.1 p.2) (hw p.1)).1
    (gate n GateOp.and G (idx p.1 p.2) (hw p.1)).2 (hw p.2)

def epF (N k : ℕ) (p : Fin N × Fin N) (x : List Bool) : Bool :=
  x.getD (idx p.1 p.2) false && highF N k p.1 x && highF N k p.2 x

theorem epB_spec (N n k : ℕ) (hn : n = N * (N - 1) / 2) (hw : Fin N → ℕ) (G : List Gate)
    (hH : ∀ v, Means n G (hw v) (highF N k v)) (p : Fin N × Fin N) (hp : p.1 < p.2) :
    Ext G (epB n N hw p G).1 2 ∧ Means n (epB n N hw p G).1 (epB n N hw p G).2 (epF N k p) := by
  obtain ⟨e1, m1⟩ := gate_spec n G _ _ _ _
    (Means_input n G (idx p.1 p.2) (by rw [hn]; exact idx_lt _ _ _ hp p.2.2)) (hH p.1)
  obtain ⟨e2, m2⟩ := gate_spec n _ _ _ _ _ m1 ((hH p.2).ext e1)
  exact ⟨e1.trans e2, m2⟩

def P (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

def Tc (c : ℕ) : Finset (Fin c × Fin c) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 < ab.2)

def Lab {N c : ℕ} (hi : Fin N → Fin c) (ab : Fin c × Fin c) : Finset (Fin N × Fin N) :=
  (P N).filter (fun p => (hi p.1 = ab.1 ∧ hi p.2 = ab.2) ∨ (hi p.1 = ab.2 ∧ hi p.2 = ab.1))

def pairsOf {c : ℕ} (A : Finset (Fin c)) : Finset (Fin c × Fin c) :=
  (A ×ˢ A).filter (fun ab => ab.1 < ab.2)

def Sk (c k : ℕ) : Finset (Finset (Fin c)) := (Finset.univ : Finset (Fin c)).powersetCard k

theorem card_P (N : ℕ) : (P N).card = N * (N - 1) / 2 := by
  rw [P, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

theorem sum_Lab {N c : ℕ} (hi : Fin N → Fin c) :
    ∑ ab ∈ Tc c, (Lab hi ab).card ≤ (P N).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_biUnion, Lab, Finset.mem_filter] at hp
    obtain ⟨_, _, hp, _⟩ := hp
    exact hp
  · intro ab hab ab' hab' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    apply hne
    simp only [Tc, Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hab hab'
    simp only [Lab, Finset.mem_filter] at h1 h2
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    rw [Fin.lt_def] at hab hab'
    apply Prod.ext <;> apply Fin.ext <;>
      rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      (rw [Fin.ext_iff] at a1 a2 b1 b2; omega)

noncomputable def qB (n N c : ℕ) (hi : Fin N → Fin c) (ewp : Fin N × Fin N → ℕ)
    (ab : Fin c × Fin c) (G : List Gate) : List Gate × ℕ :=
  chain n GateOp.or G (n + 1) ((Lab hi ab).toList.map ewp)

noncomputable def cB (n c : ℕ) (qw : Fin c × Fin c → ℕ) (A : Finset (Fin c)) (G : List Gate) :
    List Gate × ℕ :=
  chain n GateOp.and G n ((pairsOf A).toList.map qw)

noncomputable def testR1 (n N c : ℕ) (hi : Fin N → Fin c) (ewp : Fin N × Fin N → ℕ)
    (G : List Gate) : List Gate × List ℕ :=
  mapB (qB n N c hi ewp) G (Tc c).toList

noncomputable def testR2 (n N c k : ℕ) (hi : Fin N → Fin c) (ewp : Fin N × Fin N → ℕ)
    (G : List Gate) : List Gate × List ℕ :=
  mapB (cB n c (look (Tc c).toList (testR1 n N c hi ewp G).2)) (testR1 n N c hi ewp G).1
    (Sk c k).toList

noncomputable def testB (n N c k : ℕ) (hi : Fin N → Fin c) (ewp : Fin N × Fin N → ℕ)
    (G : List Gate) : List Gate × ℕ :=
  chain n GateOp.or (testR2 n N c k hi ewp G).1 (n + 1)
    ((Sk c k).toList.map (look (Sk c k).toList (testR2 n N c k hi ewp G).2))

noncomputable def qF (N c k : ℕ) (hi : Fin N → Fin c) (ab : Fin c × Fin c) (x : List Bool) : Bool :=
  (Lab hi ab).toList.any (fun p => epF N k p x)

noncomputable def cF (N c k : ℕ) (hi : Fin N → Fin c) (A : Finset (Fin c)) (x : List Bool) : Bool :=
  (pairsOf A).toList.all (fun ab => qF N c k hi ab x)

noncomputable def testF (N c k : ℕ) (hi : Fin N → Fin c) (x : List Bool) : Bool :=
  (Sk c k).toList.any (fun A => cF N c k hi A x)

theorem testB_spec (N n c k : ℕ) (hn : n = N * (N - 1) / 2) (hi : Fin N → Fin c)
    (ewp : Fin N × Fin N → ℕ) (G : List Gate) (hc : Cst n G)
    (he : ∀ p ∈ P N, Means n G (ewp p) (epF N k p)) :
    Ext G (testB n N c k hi ewp G).1 (n + c.choose k * (k * (k - 1) / 2) + c.choose k) ∧
      Means n (testB n N c k hi ewp G).1 (testB n N c k hi ewp G).2 (testF N c k hi) := by
  obtain ⟨e1, m1⟩ := mapB_spec n (qB n N c hi ewp)
    (fun G => Cst n G ∧ ∀ p ∈ P N, Means n G (ewp p) (epF N k p))
    (fun G G' L hG hE => ⟨hG.1.ext hE, fun p hp => (hG.2 p hp).ext hE⟩)
    (fun ab => (Lab hi ab).card) (qF N c k hi) (Tc c).toList
    (by
      intro ab _ G hG
      obtain ⟨e, m⟩ := chainOr_spec n G (n + 1) (fun _ => false) (Lab hi ab).toList ewp
        (fun p x => epF N k p x) hG.1.2
        (fun p hp => hG.2 p (by
          rw [Finset.mem_toList] at hp
          simp only [Lab, Finset.mem_filter] at hp
          exact hp.1))
      unfold qB
      exact ⟨by simpa using e, m.congr (fun x => by simp [qF])⟩)
    G ⟨hc, he⟩
  have hc1 : Cst n (testR1 n N c hi ewp G).1 := hc.ext e1
  obtain ⟨e2, m2⟩ := mapB_spec n (cB n c (look (Tc c).toList (testR1 n N c hi ewp G).2))
    (fun G' => Cst n G' ∧ ∀ ab ∈ (Tc c).toList,
      Means n G' (look (Tc c).toList (testR1 n N c hi ewp G).2 ab) (qF N c k hi ab))
    (fun G G' L hG hE => ⟨hG.1.ext hE, fun p hp => (hG.2 p hp).ext hE⟩)
    (fun _ => k * (k - 1) / 2) (cF N c k hi) (Sk c k).toList
    (by
      intro A hA G' hG
      rw [Finset.mem_toList] at hA
      simp only [Sk, Finset.mem_powersetCard] at hA
      obtain ⟨e, m⟩ := chainAnd_spec n G' n (fun _ => true) (pairsOf A).toList
        (look (Tc c).toList (testR1 n N c hi ewp G).2) (fun ab x => qF N c k hi ab x) hG.1.1
        (fun ab hab => hG.2 ab (by
          rw [Finset.mem_toList] at hab ⊢
          simp only [pairsOf, Finset.mem_filter] at hab
          simp [Tc, hab.2]))
      unfold cB
      refine ⟨e.mono (le_of_eq ?_), m.congr (fun x => by simp [cF])⟩
      rw [Finset.length_toList, pairsOf, Finset.card_product_filter_lt, hA.2,
        Nat.choose_two_right])
    (testR1 n N c hi ewp G).1 ⟨hc1, m1⟩
  have hc2 : Cst n (testR2 n N c k hi ewp G).1 := hc1.ext e2
  obtain ⟨e3, m3⟩ := chainOr_spec n (testR2 n N c k hi ewp G).1 (n + 1) (fun _ => false)
    (Sk c k).toList (look (Sk c k).toList (testR2 n N c k hi ewp G).2)
    (fun A x => cF N c k hi A x) hc2.2 m2
  unfold testB
  refine ⟨((e1.trans e2).trans e3).mono ?_, m3.congr (fun x => by simp [testF])⟩
  have hs : ((Tc c).toList.map (fun ab => (Lab hi ab).card)).sum ≤ n := by
    rw [Finset.sum_map_toList, hn, ← card_P N]
    exact sum_Lab hi
  simp only [List.map_const', List.sum_replicate, Finset.length_toList, Sk,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

noncomputable def B1 (N k : ℕ) : List Gate × List ℕ :=
  mapB (highB (N * (N - 1) / 2) N k) G0 (List.finRange N)

noncomputable def B2 (N k : ℕ) : List Gate × List ℕ :=
  mapB (epB (N * (N - 1) / 2) N (look (List.finRange N) (B1 N k).2)) (B1 N k).1 (P N).toList

noncomputable def B3 (N k m c : ℕ) (h : Fin m → Fin N → Fin c) : List Gate × List ℕ :=
  mapB (fun i G => testB (N * (N - 1) / 2) N c k (h i) (look (P N).toList (B2 N k).2) G)
    (B2 N k).1 (List.finRange m)

noncomputable def B4 (N k m c : ℕ) (h : Fin m → Fin N → Fin c) : List Gate × List ℕ :=
  thrB (N * (N - 1) / 2) (m / 2) (B3 N k m c h).1 (N * (N - 1) / 2) (N * (N - 1) / 2 + 1)
    ((List.finRange m).map (look (List.finRange m) (B3 N k m c h).2))

noncomputable def theC (N k m c : ℕ) (h : Fin m → Fin N → Fin c) : Circuit :=
  ⟨(B4 N k m c h).1, (B4 N k m c h).2.getD (m / 2 + 1) 0⟩

noncomputable def outF (N c k m : ℕ) (h : Fin m → Fin N → Fin c) (x : List Bool) : Bool :=
  decide (m / 2 + 1 ≤ ((List.finRange m).map (fun i => testF N c k (h i) x)).count true)

theorem theC_spec (N k m c : ℕ) (h : Fin m → Fin N → Fin c) (hk : 1 ≤ k) :
    Ext G0 (theC N k m c h).gates (N * (2 * k * N) + N * (N - 1) / 2 * 2 +
      m * (N * (N - 1) / 2 + c.choose k * (k * (k - 1) / 2) + c.choose k) +
      2 * (m / 2 + 1) * m) ∧
    Means (N * (N - 1) / 2) (theC N k m c h).gates (theC N k m c h).output (outF N c k m h) := by
  obtain ⟨e1, m1⟩ := mapB_spec (N * (N - 1) / 2) (highB (N * (N - 1) / 2) N k)
    (Cst (N * (N - 1) / 2)) (fun G G' L hG hE => hG.ext hE) (fun _ => 2 * (k - 1 + 1) * N)
    (highF N k) (List.finRange N)
    (fun v _ G hG => highB_spec N (N * (N - 1) / 2) k rfl v G hG) G0 (Cst_G0 _)
  have hc1 : Cst (N * (N - 1) / 2) (B1 N k).1 := (Cst_G0 _).ext e1
  obtain ⟨e2, m2⟩ := mapB_spec (N * (N - 1) / 2)
    (epB (N * (N - 1) / 2) N (look (List.finRange N) (B1 N k).2))
    (fun G => Cst (N * (N - 1) / 2) G ∧ ∀ v, Means (N * (N - 1) / 2) G
      (look (List.finRange N) (B1 N k).2 v) (highF N k v))
    (fun G G' L hG hE => ⟨hG.1.ext hE, fun v => (hG.2 v).ext hE⟩)
    (fun _ => 2) (epF N k) (P N).toList
    (fun p hp G hG => epB_spec N (N * (N - 1) / 2) k rfl _ G hG.2 p (by
      rw [Finset.mem_toList] at hp
      simp only [P, Finset.mem_filter] at hp
      exact hp.2))
    (B1 N k).1 ⟨hc1, fun v => m1 v (List.mem_finRange v)⟩
  have hc2 : Cst (N * (N - 1) / 2) (B2 N k).1 := hc1.ext e2
  obtain ⟨e3, m3⟩ := mapB_spec (N * (N - 1) / 2)
    (fun i G => testB (N * (N - 1) / 2) N c k (h i) (look (P N).toList (B2 N k).2) G)
    (fun G => Cst (N * (N - 1) / 2) G ∧ ∀ p ∈ P N, Means (N * (N - 1) / 2) G
      (look (P N).toList (B2 N k).2 p) (epF N k p))
    (fun G G' L hG hE => ⟨hG.1.ext hE, fun p hp => (hG.2 p hp).ext hE⟩)
    (fun _ => N * (N - 1) / 2 + c.choose k * (k * (k - 1) / 2) + c.choose k)
    (fun i => testF N c k (h i)) (List.finRange m)
    (fun i _ G hG => testB_spec N (N * (N - 1) / 2) c k rfl (h i) _ G hG.1 hG.2)
    (B2 N k).1 ⟨hc2, fun p hp => m2 p (Finset.mem_toList.mpr hp)⟩
  have hc3 : Cst (N * (N - 1) / 2) (B3 N k m c h).1 := hc2.ext e3
  obtain ⟨e4, m4⟩ := thrB_spec (N * (N - 1) / 2) (m / 2) (B3 N k m c h).1 (N * (N - 1) / 2)
    (N * (N - 1) / 2 + 1) (List.finRange m) (look (List.finRange m) (B3 N k m c h).2)
    (fun i x => testF N c k (h i) x) hc3.1 hc3.2 m3
  refine ⟨(((e1.trans e2).trans e3).trans e4).mono (le_of_eq ?_), ?_⟩
  · simp only [List.map_const', List.sum_replicate, List.length_finRange, Finset.length_toList,
      card_P, smul_eq_mul, show k - 1 + 1 = k by omega]
  · exact (m4 (m / 2 + 1) (by omega)).congr (fun x => rfl)

theorem count_fin {α : Type} (f : α → Bool) : ∀ l : List α,
    (l.map f).count true = (l.map (fun i => if f i = true then 1 else 0)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [ih, h] <;> omega

theorem count_finRange (N : ℕ) (f : Fin N → Bool) :
    ((List.finRange N).map f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_def, count_fin]

theorem highF_iff (N k : ℕ) (v : Fin N) (xs : List Bool) :
    highF N k v xs = true ↔ k - 1 ≤ (Finset.univ.filter (fun u : Fin N =>
      ((u : ℕ) < (v : ℕ) ∧ xs.getD ((v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ)) false = true) ∨
      ((v : ℕ) < (u : ℕ) ∧ xs.getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (v : ℕ)) false = true))).card := by
  simp only [highF, decide_eq_true_eq, count_finRange, adj]
  exact Iff.rfl

theorem test_correct (N c k : ℕ) (hk : 2 ≤ k) (hi : Fin N → Fin c) (xs : List Bool)
    (hinj : ∀ u, highF N k u xs = true → ∀ v, highF N k v xs = true → hi u = hi v → u = v) :
    testF N c k hi xs = true ↔ ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K,
      (i : ℕ) < (j : ℕ) → xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  simp only [testF, cF, qF, List.any_eq_true, List.all_eq_true, Finset.mem_toList]
  constructor
  · rintro ⟨A, hA, hall⟩
    simp only [Sk, Finset.mem_powersetCard] at hA
    have hq : ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ u v : Fin N, u < v ∧
        ((hi u = a ∧ hi v = b) ∨ (hi u = b ∧ hi v = a)) ∧ xs.getD (idx u v) false = true ∧
        highF N k u xs = true ∧ highF N k v xs = true := by
      intro a ha b hb hab
      obtain ⟨p, hp, he⟩ := hall (a, b) (by simp [pairsOf, ha, hb, hab])
      simp only [Lab, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [epF, Bool.and_eq_true] at he
      exact ⟨p.1, p.2, hp.1, hp.2, he.1.1, he.1.2, he.2⟩
    have hinjK : Set.InjOn hi
        (Finset.univ.filter (fun u : Fin N => highF N k u xs = true ∧ hi u ∈ A) : Set (Fin N)) := by
      intro u hu v hv huv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact hinj u hu.1 v hv.1 huv
    have himg : (Finset.univ.filter (fun u : Fin N => highF N k u xs = true ∧ hi u ∈ A)).image hi
        = A := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩
        exact hu
      · intro ha
        obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
        rcases lt_or_gt_of_ne hba with hlt | hlt
        · obtain ⟨u, v, _, hc, _, hu, hv⟩ := hq b hb a ha hlt
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨v, ⟨hv, h2 ▸ ha⟩, h2⟩
          · exact ⟨u, ⟨hu, h1 ▸ ha⟩, h1⟩
        · obtain ⟨u, v, _, hc, _, hu, hv⟩ := hq a ha b hb hlt
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨u, ⟨hu, h1 ▸ ha⟩, h1⟩
          · exact ⟨v, ⟨hv, h2 ▸ ha⟩, h2⟩
    refine ⟨Finset.univ.filter (fun u : Fin N => highF N k u xs = true ∧ hi u ∈ A), ?_, ?_⟩
    · rw [← Finset.card_image_of_injOn hinjK, himg, hA.2]
    · intro i hi' j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj
      have hne : hi i ≠ hi j := fun e => by
        have := hinj i hi'.1 j hj.1 e
        subst this
        omega
      have key : ∀ u v : Fin N, u < v → ((hi u = hi i ∧ hi v = hi j) ∨ (hi u = hi j ∧ hi v = hi i)) →
          highF N k u xs = true → highF N k v xs = true → xs.getD (idx u v) false = true →
          xs.getD (idx i j) false = true := by
        intro u v huv hc hu hv he
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj u hu i hi'.1 h1, hinj v hv j hj.1 h2] at he
          exact he
        · rw [hinj u hu j hj.1 h1, hinj v hv i hi'.1 h2] at huv
          rw [Fin.lt_def] at huv
          omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨u, v, huv, hc, he, hu, hv⟩ := hq _ hi'.2 _ hj.2 hlt
        exact key u v huv hc hu hv he
      · obtain ⟨u, v, huv, hc, he, hu, hv⟩ := hq _ hj.2 _ hi'.2 hlt
        exact key u v huv hc.symm hu hv he
  · rintro ⟨K, hK, hcl⟩
    have hadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj xs u v = true := by
      intro u hu v hv hne
      simp only [adj, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact ⟨h, hcl u hu v hv h⟩
      · right; exact ⟨h, hcl v hv u hu h⟩
    have hhigh : ∀ v ∈ K, highF N k v xs = true := by
      intro v hv
      simp only [highF, decide_eq_true_eq, count_finRange]
      calc k - 1 = (K.erase v).card := by rw [Finset.card_erase_of_mem hv, hK]
        _ ≤ _ := Finset.card_le_card (fun u hu => by
              rw [Finset.mem_erase] at hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hadj u hu.2 v hv hu.1)
    have hinjK : Set.InjOn hi (K : Set (Fin N)) :=
      fun u hu v hv e => hinj u (hhigh u hu) v (hhigh v hv) e
    refine ⟨K.image hi, ?_, ?_⟩
    · simp only [Sk, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injOn hinjK, hK]⟩
    · intro ab hab
      simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hab
      obtain ⟨⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩, hlt⟩ := hab
      have hne : u ≠ v := by
        rintro rfl
        rw [← hua, ← hvb] at hlt
        exact lt_irrefl _ hlt
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(u, v), ?_, ?_⟩
        · simp [Lab, P, h, hua, hvb]
        · simp only [epF, Bool.and_eq_true]
          exact ⟨⟨hcl u hu v hv h, hhigh u hu⟩, hhigh v hv⟩
      · refine ⟨(v, u), ?_, ?_⟩
        · simp [Lab, P, h, hua, hvb]
        · simp only [epF, Bool.and_eq_true]
          exact ⟨⟨hcl v hv u hu h, hhigh v hv⟩, hhigh u hu⟩

theorem maj (m : ℕ) (T G : Finset (Fin m)) (hG : m < 2 * G.card) (Q : Prop)
    (hT : ∀ i ∈ G, (i ∈ T ↔ Q)) : (m / 2 + 1 ≤ T.card ↔ Q) := by
  by_cases hQ : Q
  · have := Finset.card_le_card (fun i hi => (hT i hi).2 hQ : G ⊆ T)
    simp only [hQ, iff_true]
    omega
  · have hd : Disjoint T G := Finset.disjoint_right.mpr (fun i hi hiT => hQ ((hT i hi).1 hiT))
    have h1 := Finset.card_union_of_disjoint hd
    have h2 := Finset.card_le_univ (T ∪ G)
    simp only [Fintype.card_fin] at h2
    simp only [hQ, iff_false]
    omega

theorem correct (N k s m c : ℕ) (h : Fin m → Fin N → Fin c) (hk : 2 ≤ k)
    (hS : ∀ S : Finset (Fin N), S.card ≤ s →
      m < 2 * (Finset.univ.filter (fun i : Fin m => ∀ u ∈ S, ∀ v ∈ S, h i u = h i v → u = v)).card)
    (xs : List Bool)
    (hprom : (Finset.univ.filter (fun v : Fin N => k - 1 ≤
          (Finset.univ.filter (fun u : Fin N =>
            ((u : ℕ) < (v : ℕ) ∧ xs.getD ((v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ)) false = true) ∨
            ((v : ℕ) < (u : ℕ) ∧ xs.getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (v : ℕ)) false = true))).card)).card
          ≤ s) :
    outF N c k m h xs = true ↔
      ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        xs.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  have hHs : Finset.univ.filter (fun v : Fin N => highF N k v xs = true) =
      Finset.univ.filter (fun v : Fin N => k - 1 ≤
          (Finset.univ.filter (fun u : Fin N =>
            ((u : ℕ) < (v : ℕ) ∧ xs.getD ((v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ)) false = true) ∨
            ((v : ℕ) < (u : ℕ) ∧ xs.getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (v : ℕ)) false = true))).card) :=
    Finset.filter_congr (fun v _ => highF_iff N k v xs)
  have hgood := hS (Finset.univ.filter (fun v : Fin N => highF N k v xs = true)) (by rw [hHs]; exact hprom)
  simp only [outF, decide_eq_true_eq, count_finRange]
  apply maj m _ _ hgood
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  apply test_correct N c k hk (h i) xs
  intro u hu v hv e
  exact hi u (by simp [hu]) v (by simp [hv]) e

end PEqualNP.Outside.L_clb_782_aux

open PEqualNP.Outside.L_clb_782_aux in
theorem PEqualNP.Outside.L_clb_782 : (
  ∀ (N k s m c : ℕ) (h : Fin m → Fin N → Fin c),
    2 ≤ k →
    (∀ S : Finset (Fin N), S.card ≤ s →
      m < 2 * (Finset.univ.filter (fun i : Fin m => ∀ u ∈ S, ∀ v ∈ S, h i u = h i v → u = v)).card) →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ 2 * N ^ 2 * k + 2 * N + 2 * (N * (N - 1) / 2) +
        m * (N * (N - 1) / 2 + c ^ 2 + c.choose k * (k ^ 2 + 2)) + (m + 2) ^ 2 ∧
      ∀ x : Fin (N * (N - 1) / 2) → Bool,
        (Finset.univ.filter (fun v : Fin N => k - 1 ≤
          (Finset.univ.filter (fun u : Fin N =>
            ((u : ℕ) < (v : ℕ) ∧ (List.ofFn x).getD ((v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ)) false = true) ∨
            ((v : ℕ) < (u : ℕ) ∧ (List.ofFn x).getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (v : ℕ)) false = true))).card)).card
          ≤ s →
        (M.eval (List.ofFn x) = true ↔
          ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
  ) := by
  intro N k s m c h hk hS
  obtain ⟨⟨H, eH, lH, oH⟩, mC⟩ := theC_spec N k m c h (by omega)
  refine ⟨theC N k m c h, ?_, ?_, ?_⟩
  · intro g hg
    rw [eH] at hg
    rcases List.mem_append.mp hg with hg | hg
    · simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
    · obtain ⟨h1 | h1, h2⟩ := oH g hg
      · exact ⟨by simp [h1], h2⟩
      · exact ⟨by simp [h1], h2⟩
  · show (theC N k m c h).gates.length ≤ _
    rw [eH, List.length_append]
    have hG0 : G0.length = 2 := rfl
    have a2 : c.choose k * (k * (k - 1) / 2) + c.choose k ≤ c.choose k * (k ^ 2 + 2) := by
      have h1 : k * (k - 1) / 2 ≤ k ^ 2 := by
        have := Nat.div_le_self (k * (k - 1)) 2
        have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left _ (by omega)
        rw [pow_two]; omega
      calc c.choose k * (k * (k - 1) / 2) + c.choose k = c.choose k * (k * (k - 1) / 2 + 1) := by
            ring
        _ ≤ c.choose k * (k ^ 2 + 2) := Nat.mul_le_mul_left _ (by omega)
    have a3 : m * (N * (N - 1) / 2 + c.choose k * (k * (k - 1) / 2) + c.choose k) ≤
        m * (N * (N - 1) / 2 + c ^ 2 + c.choose k * (k ^ 2 + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have a4 : 2 * (m / 2 + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right _ (by omega)
    have a5 : (m + 2) ^ 2 = (m + 2) * m + 2 * m + 4 := by ring
    have a1 : N * (2 * k * N) = 2 * N ^ 2 * k := by ring
    rw [hG0, a5]
    omega
  · intro x hprom
    have hev : (theC N k m c h).eval (List.ofFn x) = outF N c k m h (List.ofFn x) :=
      mC.2 _ (by simp)
    rw [hev]
    exact correct N k s m c h hk hS _ hprom
