import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171493_aux

open PEqualNP.CircuitLowerBounds

def stepG {α : Type} (d : α) (f : GateOp → List α → α) (w : List α) (g : Gate) : List α :=
  w ++ [f g.op (g.inputs.map fun i => w.getD i d)]

def tgo (ct : ℕ → Bool) (ren : ℕ → ℕ) : GateOp → List ℕ → Gate
  | .or, ins => if ins.any ct then ⟨.and, []⟩ else ⟨.or, ins.map ren⟩
  | op, ins => ⟨op, (ins.filter (fun i => !ct i)).map ren⟩

def tg (ct : ℕ → Bool) (ren : ℕ → ℕ) (g : Gate) : Gate := tgo ct ren g.op g.inputs

def ct (M N : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (i : ℕ) : Bool :=
  if h : i < M then decide (pr ⟨i, h⟩ = Sum.inl true) else false

def ren (M N L : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (i : ℕ) : ℕ :=
  if h : i < M then
    Sum.elim (fun _ => 2 * N + L) (fun es : Fin N × Bool => if es.2 then (es.1 : ℕ) else N + es.1)
      (pr ⟨i, h⟩)
  else 2 * N + (i - M)

theorem fold_length {α : Type} (d : α) (f : GateOp → List α → α) :
    ∀ (gs : List Gate) (w : List α), (gs.foldl (stepG d f) w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp [ih, stepG]; omega

theorem fold_getD {α : Type} (d : α) (f : GateOp → List α → α) :
    ∀ (gs : List Gate) (w : List α) (i : ℕ), i < w.length →
      (gs.foldl (stepG d f) w).getD i d = w.getD i d := by
  intro gs
  induction gs with
  | nil => intro w i _; simp
  | cons g gs ih =>
    intro w i hi
    rw [List.foldl_cons, ih _ i (by simp [stepG]; omega)]
    simp only [stepG]
    rw [List.getD_append _ _ _ _ hi]

theorem tg_inputs (ct : ℕ → Bool) (ren : ℕ → ℕ) (g : Gate) (a : ℕ)
    (ha : a ∈ (tg ct ren g).inputs) : ∃ i ∈ g.inputs, ct i = false ∧ a = ren i := by
  rcases g with ⟨op, ins⟩
  cases op with
  | or =>
    simp only [tg, tgo] at ha
    split_ifs at ha with h
    · simp at ha
    · simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
      simp only [List.mem_map] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨i, hi, h i hi, rfl⟩
  | _ =>
    simp only [tg, tgo, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    obtain ⟨i, ⟨hi, hc⟩, rfl⟩ := ha
    exact ⟨i, hi, hc, rfl⟩

theorem step1 {α : Type} (d : α) (f : GateOp → List α → α) (R : α → α → Prop) (hRd : R d d)
    (M N L : ℕ) (ct : ℕ → Bool) (ren : ℕ → ℕ) (tg : Gate → Gate) (dt : α)
    (hct : ∀ i, ct i = true → i < M)
    (hrenH : ∀ i, M ≤ i → ren i = 2 * N + (i - M))
    (hrenL : ∀ i < M, ren i < 2 * N ∨ 2 * N + L ≤ ren i)
    (hstep : ∀ (g : Gate) (rC rP : ℕ → α), (g.op = .and ∨ g.op = .or) →
       (∀ i ∈ g.inputs, ct i = false → R (rP (ren i)) (rC i)) →
       (∀ i ∈ g.inputs, ct i = true → rC i = dt) →
       R (f (tg g).op ((tg g).inputs.map rP)) (f g.op (g.inputs.map rC)))
    (g : Gate) (hg : g.op = .and ∨ g.op = .or) (k : ℕ) (hk : k < L) (wC wP : List α)
    (hC : wC.length = M + k) (hP : wP.length = 2 * N + k)
    (hinv : ∀ i, ct i = false → R (wP.getD (ren i) d) (wC.getD i d))
    (hdt : ∀ i < M, ct i = true → wC.getD i d = dt) :
    ∀ i, ct i = false → R ((stepG d f wP (tg g)).getD (ren i) d) ((stepG d f wC g).getD i d) := by
  intro i hi
  unfold stepG
  rcases lt_trichotomy i (M + k) with h | h | h
  · rw [List.getD_append wC _ _ _ (by omega)]
    by_cases hiM : i < M
    · rcases hrenL i hiM with h1 | h1
      · rw [List.getD_append wP _ _ _ (by omega)]; exact hinv i hi
      · have := hinv i hi
        rw [List.getD_eq_default wP _ (by omega)] at this
        rw [List.getD_eq_default (wP ++ _) _ (by simp; omega)]
        exact this
    · rw [List.getD_append wP _ _ _ (by rw [hrenH i (by omega)]; omega)]; exact hinv i hi
  · subst h
    rw [hrenH _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega)]
    simp only [show 2 * N + (M + k - M) - wP.length = 0 by omega,
      show M + k - wC.length = 0 by omega, List.getD_cons_zero]
    apply hstep g _ _ hg
    · intro j _ hj; exact hinv j hj
    · intro j _ hj; exact hdt j (hct j hj) hj
  · rw [List.getD_eq_default (wC ++ _) _ (by simp; omega),
      List.getD_eq_default (wP ++ _) _ (by simp; rw [hrenH i (by omega)]; omega)]
    exact hRd

theorem sim {α : Type} (d : α) (f : GateOp → List α → α) (R : α → α → Prop) (hRd : R d d)
    (M N L : ℕ) (ct : ℕ → Bool) (ren : ℕ → ℕ) (tg : Gate → Gate) (dt : α)
    (hct : ∀ i, ct i = true → i < M)
    (hrenH : ∀ i, M ≤ i → ren i = 2 * N + (i - M))
    (hrenL : ∀ i < M, ren i < 2 * N ∨ 2 * N + L ≤ ren i)
    (hstep : ∀ (g : Gate) (rC rP : ℕ → α), (g.op = .and ∨ g.op = .or) →
       (∀ i ∈ g.inputs, ct i = false → R (rP (ren i)) (rC i)) →
       (∀ i ∈ g.inputs, ct i = true → rC i = dt) →
       R (f (tg g).op ((tg g).inputs.map rP)) (f g.op (g.inputs.map rC))) :
    ∀ (gs : List Gate) (k : ℕ) (wC wP : List α), (∀ g ∈ gs, g.op = .and ∨ g.op = .or) →
      k + gs.length ≤ L → wC.length = M + k → wP.length = 2 * N + k →
      (∀ i, ct i = false → R (wP.getD (ren i) d) (wC.getD i d)) →
      (∀ i < M, ct i = true → wC.getD i d = dt) →
      ∀ i, ct i = false →
        R (((gs.map tg).foldl (stepG d f) wP).getD (ren i) d) ((gs.foldl (stepG d f) wC).getD i d) := by
  intro gs
  induction gs with
  | nil => intro k wC wP _ _ _ _ hinv _; simpa using hinv
  | cons g gs ih =>
    intro k wC wP hgs hkL hC hP hinv hdt
    simp only [List.map_cons, List.foldl_cons]
    simp only [List.length_cons] at hkL
    apply ih (k + 1) _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (by omega)
      (by simp [stepG, hC]; omega) (by simp [stepG, hP]; omega)
    · exact step1 d f R hRd M N L ct ren tg dt hct hrenH hrenL hstep g
        (hgs g List.mem_cons_self) k (by omega) wC wP hC hP hinv hdt
    · intro i hi hc
      simp only [stepG]
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hdt i hi hc

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {m : ℕ} (h : ∀ a ∈ l, a ≤ m) : l.foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem depth_eq (P : Circuit) (n : ℕ) : P.depth n =
    (P.gates.foldl (stepG 0 (fun _ l => l.foldr max 0 + 1)) (List.replicate n 0)).getD P.output 0 :=
  rfl

theorem eval_eq (P : Circuit) (x : List Bool) : P.eval x =
    (P.gates.foldl (stepG false (fun op l => op.eval l)) x).getD P.output false := rfl

theorem rep_getD (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem tg_op (c : ℕ → Bool) (r : ℕ → ℕ) (g : Gate) (hg : g.op = .and ∨ g.op = .or) :
    (tg c r g).op = .and ∨ (tg c r g).op = .or := by
  rcases g with ⟨op, ins⟩
  simp only at hg
  rcases hg with rfl | rfl
  · simp [tg, tgo]
  · simp only [tg, tgo]; split_ifs <;> simp

theorem stepV (c : ℕ → Bool) (r : ℕ → ℕ) (g : Gate) (rC rP : ℕ → Bool)
    (hg : g.op = .and ∨ g.op = .or)
    (hR : ∀ i ∈ g.inputs, c i = false → rP (r i) = rC i)
    (hT : ∀ i ∈ g.inputs, c i = true → rC i = true) :
    (tg c r g).op.eval ((tg c r g).inputs.map rP) = g.op.eval (g.inputs.map rC) := by
  rcases g with ⟨op, ins⟩
  simp only at hg hR hT ⊢
  rcases hg with rfl | rfl
  · simp only [tg, tgo, GateOp.eval]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp only [List.mem_map, List.mem_filter, id]
    constructor
    · rintro H _ ⟨i, hi, rfl⟩
      cases hc : c i
      · rw [← hR i hi hc]
        exact H _ ⟨r i, ⟨i, ⟨hi, by simp [hc]⟩, rfl⟩, rfl⟩
      · exact hT i hi hc
    · rintro H _ ⟨a, ⟨i, ⟨hi, hc⟩, rfl⟩, rfl⟩
      rw [hR i hi (by simpa using hc)]
      exact H _ ⟨i, hi, rfl⟩
  · simp only [tg, tgo]
    split_ifs with h
    · simp only [List.any_eq_true] at h
      obtain ⟨i, hi, hc⟩ := h
      simp only [GateOp.eval, List.map_nil, List.all_nil]
      symm; rw [List.any_eq_true]
      exact ⟨rC i, List.mem_map.mpr ⟨i, hi, rfl⟩, by simp [hT i hi hc]⟩
    · simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
      simp only [GateOp.eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact hR i hi (h i hi)

theorem stepD (c : ℕ → Bool) (r : ℕ → ℕ) (g : Gate) (rC rP : ℕ → ℕ)
    (hR : ∀ i ∈ g.inputs, c i = false → rP (r i) ≤ rC i) :
    ((tg c r g).inputs.map rP).foldr max 0 + 1 ≤ (g.inputs.map rC).foldr max 0 + 1 := by
  apply Nat.add_le_add_right
  apply foldr_max_le
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, hc, rfl⟩ := tg_inputs c r g j hj
  exact le_trans (hR i hi hc) (le_foldr_max (List.mem_map.mpr ⟨i, hi, rfl⟩))

theorem ct_lt (M N : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (i : ℕ) (h : ct M N pr i = true) :
    i < M := by
  unfold ct at h
  split_ifs at h with h1
  · exact h1

theorem ren_hi (M N L : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (i : ℕ) (h : M ≤ i) :
    ren M N L pr i = 2 * N + (i - M) := by
  unfold ren
  simp only [show ¬ i < M by omega, ↓reduceDIte]

theorem ren_lo (M N L : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (i : ℕ) (h : i < M) :
    ren M N L pr i < 2 * N ∨ 2 * N + L ≤ ren M N L pr i := by
  unfold ren
  simp only [h, ↓reduceDIte]
  rcases pr ⟨i, h⟩ with b | ⟨e, b⟩
  · right; simp
  · left
    have := e.isLt
    cases b <;> simp <;> omega

theorem init_val (M N L : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (y : Fin N → Bool) (i : ℕ)
    (hc : ct M N pr i = false) :
    (List.ofFn y ++ (List.ofFn y).map (fun b => !b)).getD (ren M N L pr i) false =
      (List.ofFn (fun p : Fin M => Sum.elim (fun b : Bool => b)
        (fun es : Fin N × Bool => y es.1 == es.2) (pr p))).getD i false := by
  by_cases hi : i < M
  · unfold ren
    unfold ct at hc
    simp only [hi, ↓reduceDIte] at hc ⊢
    have hx : (List.ofFn (fun p : Fin M => Sum.elim (fun b : Bool => b)
        (fun es : Fin N × Bool => y es.1 == es.2) (pr p))).getD i false =
        Sum.elim (fun b : Bool => b) (fun es : Fin N × Bool => y es.1 == es.2) (pr ⟨i, hi⟩) := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hx]
    rcases hp : pr ⟨i, hi⟩ with b | ⟨e, b⟩
    · rw [hp] at hc
      cases b
      · simp only [Sum.elim_inl]
        rw [List.getD_eq_default _ _ (by simp; omega)]
      · simp at hc
    · have he := e.isLt
      cases b
      · simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD, he]
      · simp only [Sum.elim_inr, ↓reduceIte]
        rw [List.getD_append _ _ _ _ (by simp [he])]
        simp [List.getD_eq_getElem?_getD, he]
  · rw [ren_hi M N L pr i (by omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem init_true (M N : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (y : Fin N → Bool) (i : ℕ)
    (hi : i < M) (hc : ct M N pr i = true) :
    (List.ofFn (fun p : Fin M => Sum.elim (fun b : Bool => b)
        (fun es : Fin N × Bool => y es.1 == es.2) (pr p))).getD i false = true := by
  unfold ct at hc
  simp only [hi, ↓reduceDIte] at hc
  have hp : pr ⟨i, hi⟩ = Sum.inl true := by simpa using hc
  simp [List.getD_eq_getElem?_getD, hi, hp]

end PEqualNP.Outside.L_meta_171493_aux

open PEqualNP.Outside.L_meta_171493_aux in
theorem PEqualNP.Outside.L_meta_171493 : (
  ∀ (M N : ℕ) (pr : Fin M → Bool ⊕ (Fin N × Bool)) (C : PEqualNP.CircuitLowerBounds.Circuit),
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ P.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      P.size ≤ C.size + 1 ∧
      ((∃ y : Fin N → Bool, C.eval (List.ofFn (fun p : Fin (M) => Sum.elim (fun b : Bool => b) (fun es : Fin (N) × Bool => y es.1 == es.2) (pr p))) = false) → P.size = C.size) ∧
      P.depth (2 * N) ≤ max (C.depth M) 1 ∧
      ∀ y : Fin N → Bool,
        P.eval (List.ofFn y ++ (List.ofFn y).map (fun b => !b)) = C.eval (List.ofFn (fun p : Fin (M) => Sum.elim (fun b : Bool => b) (fun es : Fin (N) × Bool => y es.1 == es.2) (pr p)))
  ) := by
  intro M N pr C hC
  obtain ⟨L, hL⟩ : ∃ L, L = C.gates.length := ⟨_, rfl⟩
  have hV : ∀ (y : Fin N → Bool) (i : ℕ), ct M N pr i = false →
      ((C.gates.map (tg (ct M N pr) (ren M N L pr))).foldl
        (stepG false (fun op l => op.eval l)) (List.ofFn y ++ (List.ofFn y).map (fun b => !b))).getD
          (ren M N L pr i) false =
      (C.gates.foldl (stepG false (fun op l => op.eval l)) (List.ofFn (fun p : Fin M =>
        Sum.elim (fun b : Bool => b) (fun es : Fin N × Bool => y es.1 == es.2) (pr p)))).getD i false := by
    intro y
    exact sim false (fun op l => op.eval l) Eq rfl M N L (ct M N pr) (ren M N L pr)
      (tg (ct M N pr) (ren M N L pr)) true (ct_lt M N pr) (ren_hi M N L pr) (ren_lo M N L pr)
      (fun g rC rP hg hR hT => stepV _ _ g rC rP hg hR hT) C.gates 0 _ _ hC (by omega)
      (by simp) (by simp; omega) (init_val M N L pr y) (init_true M N pr y)
  have hD : ∀ (i : ℕ), ct M N pr i = false →
      ((C.gates.map (tg (ct M N pr) (ren M N L pr))).foldl
        (stepG 0 (fun _ l => l.foldr max 0 + 1)) (List.replicate (2 * N) 0)).getD
          (ren M N L pr i) 0 ≤
      (C.gates.foldl (stepG 0 (fun _ l => l.foldr max 0 + 1)) (List.replicate M 0)).getD i 0 :=
    sim 0 (fun _ l => l.foldr max 0 + 1) (· ≤ ·) le_rfl M N L (ct M N pr) (ren M N L pr)
      (tg (ct M N pr) (ren M N L pr)) 0 (ct_lt M N pr) (ren_hi M N L pr) (ren_lo M N L pr)
      (fun g rC rP _ hR _ => stepD _ _ g rC rP hR) C.gates 0 _ _ hC (by omega)
      (by simp) (by simp)
      (fun i _ => by rw [rep_getD]; exact Nat.zero_le _) (fun i _ _ => rep_getD _ _)
  have hops : ∀ g ∈ C.gates.map (tg (ct M N pr) (ren M N L pr)),
      g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact tg_op _ _ g' (hC g' hg')
  by_cases ho : ct M N pr C.output = true
  · have hoM := ct_lt M N pr _ ho
    have hCt : ∀ y : Fin N → Bool, C.eval (List.ofFn (fun p : Fin M =>
        Sum.elim (fun b : Bool => b) (fun es : Fin N × Bool => y es.1 == es.2) (pr p))) = true := by
      intro y
      rw [eval_eq, fold_getD _ _ _ _ _ (by simpa using hoM)]
      exact init_true M N pr y _ hoM ho
    refine ⟨⟨C.gates.map (tg (ct M N pr) (ren M N L pr)) ++ [⟨.and, []⟩], 2 * N + L⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hops g h
      · simp at h; subst h; simp
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · rintro ⟨y, hy⟩
      rw [hCt y] at hy
      exact absurd hy (by simp)
    · rw [depth_eq]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stepG]
      rw [List.getD_append_right _ _ _ _ (by rw [fold_length]; simp; omega)]
      rw [fold_length]
      simp [hL]
    · intro y
      rw [hCt y, eval_eq]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stepG]
      rw [List.getD_append_right _ _ _ _ (by rw [fold_length]; simp; omega)]
      rw [fold_length]
      simp [PEqualNP.CircuitLowerBounds.GateOp.eval, hL, two_mul]
  · have ho' : ct M N pr C.output = false := by simpa using ho
    refine ⟨⟨C.gates.map (tg (ct M N pr) (ren M N L pr)), ren M N L pr C.output⟩, hops, ?_, ?_, ?_, ?_⟩
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · intro _; simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · rw [depth_eq, depth_eq]
      exact le_trans (hD _ ho') (le_max_left _ _)
    · intro y
      rw [eval_eq, eval_eq]
      exact hV y _ ho'
