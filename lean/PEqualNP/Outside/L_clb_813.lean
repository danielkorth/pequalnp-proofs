import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_813_aux

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresOf (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

def rg (ρ : ℕ → Bool) (k : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨if ρ k then GateOp.and else GateOp.or, []⟩
  | _ => g

def replG (ρ : ℕ → Bool) : ℕ → List Gate → List Gate
  | _, [] => []
  | k, g :: gs => rg ρ k g :: replG ρ (k + 1) gs

def addOrs (n : ℕ) : Circuit → List ℕ → Circuit
  | C, [] => C
  | C, i :: W => addOrs n ⟨C.gates ++ [⟨GateOp.or, [C.output, i]⟩], n + C.gates.length⟩ W

def cnt (gs : List Gate) : ℕ := (gs.filter (fun g => g.op.eval [true] = false)).length

def LE' (u v : List Bool) : Prop := ∀ i, u.getD i false = true → v.getD i false = true

def le' {n : ℕ} (h x : Fin n → Bool) : Prop := ∀ i, h i = true → x i = true

def Mv (ρ : ℕ → Bool) (m out : ℕ) (W : List ℕ) (gs : List Gate) (w : List Bool) : Bool :=
  (wiresOf (replG ρ m gs) w).getD out false ||
    W.any (fun i => (wiresOf (replG ρ m gs) w).getD i false)

lemma wiresOf_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresOf (g :: gs) w = wiresOf gs (step w g) := rfl

lemma getD_snoc (l : List Bool) (a : Bool) (i : ℕ) (hi : i < l.length) :
    (l ++ [a]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wiresOf_prefix (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wiresOf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [wiresOf_cons, ih _ i (by simp [step]; omega)]
    exact getD_snoc _ _ _ hi

lemma replG_congr (gs : List Gate) : ∀ (ρ ρ' : ℕ → Bool) (k : ℕ),
    (∀ j, k ≤ j → ρ j = ρ' j) → replG ρ k gs = replG ρ' k gs := by
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro ρ ρ' k h
    simp only [replG]
    rw [ih ρ ρ' (k + 1) (fun j hj => h j (by omega))]
    congr 1
    simp only [rg, h k le_rfl]

lemma replG_length (ρ : ℕ → Bool) (gs : List Gate) : ∀ k, (replG ρ k gs).length = gs.length := by
  induction gs with
  | nil => intro; rfl
  | cons g gs ih => intro k; simp [replG, ih]

lemma LE'_snoc (u v : List Bool) (a b : Bool) (huv : LE' u v) (hl : u.length = v.length)
    (hab : a = true → b = true) : LE' (u ++ [a]) (v ++ [b]) := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append] at hi ⊢
  have h1 := huv i
  simp only [List.getD_eq_getElem?_getD] at h1
  by_cases hu : i < u.length
  · have hv : i < v.length := hl ▸ hu
    simp only [hu, hv, ite_true] at hi ⊢
    exact h1 hi
  · have hv : ¬ i < v.length := hl ▸ hu
    simp only [hu, hv, ite_false] at hi ⊢
    rw [← hl] at ⊢
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hu) with h | h
    · subst h; simp at hi ⊢; exact hab hi
    · have : 0 < i - u.length := by omega
      simp [this.ne'] at hi

lemma gate_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (u v : List Bool)
    (huv : LE' u v) :
    g.op.eval (g.inputs.map fun i => u.getD i false) = true →
      g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
  rcases hop with hop | hop <;> rw [hop] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map, id]
    rintro h b ⟨i, hi, rfl⟩
    exact huv i (h _ ⟨i, hi, rfl⟩)
  · simp only [List.any_eq_true, List.mem_map, id]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, huv i hb⟩

lemma head_mono (l : List ℕ) (u v : List Bool) (huv : LE' u v) :
    (l.map fun i => u.getD i false).headD false = true →
      (l.map fun i => v.getD i false).headD false = true := by
  cases l with
  | nil => simp
  | cons i l => simp only [List.map_cons, List.headD_cons]; exact huv i

lemma pickW (inputs : List ℕ) (m : ℕ) : ∃ I : List ℕ, I.length ≤ 1 ∧ (∀ i ∈ I, i < m) ∧
    ∀ w : List Bool, w.length = m → ∀ V : List Bool, (∀ i < m, V.getD i false = w.getD i false) →
      (inputs.map fun i => w.getD i false).headD false = I.any (fun i => V.getD i false) := by
  cases inputs with
  | nil => exact ⟨[], by simp, by simp, by intros; simp⟩
  | cons i l =>
    by_cases hi : i < m
    · refine ⟨[i], by simp, by simpa using hi, ?_⟩
      intro w _ V hV
      simp only [List.map_cons, List.headD_cons, List.any_cons, List.any_nil, Bool.or_false]
      exact (hV i hi).symm
    · refine ⟨[], by simp, by simp, ?_⟩
      intro w hw V _
      simp only [List.map_cons, List.headD_cons, List.any_nil]
      rw [List.getD_eq_default]
      omega

lemma Mv_append (ρ : ℕ → Bool) (k out : ℕ) (I W : List ℕ) (gs : List Gate) (w : List Bool) :
    Mv ρ k out (I ++ W) gs w =
      (Mv ρ k out W gs w || I.any (fun i => (wiresOf (replG ρ k gs) w).getD i false)) := by
  simp only [Mv, List.any_append]
  cases (wiresOf (replG ρ k gs) w).getD out false <;>
    cases I.any (fun i => (wiresOf (replG ρ k gs) w).getD i false) <;> simp

lemma Mv_cons_mono (ρ : ℕ → Bool) (m out : ℕ) (W : List ℕ) (g : Gate) (gs : List Gate)
    (w : List Bool) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    Mv ρ m out W (g :: gs) w = Mv ρ (m + 1) out W gs (step w g) := by
  have : rg ρ m g = g := by rcases hop with hop | hop <;> simp only [rg, hop]
  simp only [Mv, replG, this, wiresOf_cons]

lemma Mv_cons_not (ρ : ℕ → Bool) (m out : ℕ) (W : List ℕ) (g : Gate) (gs : List Gate)
    (w : List Bool) (hop : g.op = GateOp.not) (c : Bool) :
    Mv (Function.update ρ m c) m out W (g :: gs) w = Mv ρ (m + 1) out W gs (w ++ [c]) := by
  have h1 : replG (Function.update ρ m c) (m + 1) gs = replG ρ (m + 1) gs :=
    replG_congr gs _ _ _ (fun j hj => by simp [Function.update, show j ≠ m by omega])
  have h2 : step w (rg (Function.update ρ m c) m g) = w ++ [c] := by
    simp only [rg, hop, Function.update_self, step]
    cases c <;> simp [GateOp.eval]
  simp only [Mv, replG, wiresOf_cons, h1, h2]

lemma step_not (g : Gate) (hop : g.op = GateOp.not) (w : List Bool) :
    step w g = w ++ [!((g.inputs.map fun i => w.getD i false).headD false)] := by
  simp [step, hop, GateOp.eval]

theorem key {n : ℕ} (G : ℕ → Set (Fin n → Bool)) (out : ℕ) :
    ∀ (gs : List Gate) (P : (Fin n → Bool) → List Bool) (m : ℕ),
      (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
      (∀ x, (P x).length = m) →
      (∀ x y, le' x y → LE' (P x) (P y)) →
      ∀ a b (h : Fin n → Bool), a + 2 ^ cnt gs ≤ b → h ∈ G a →
      (∀ j, a ≤ j → j ≤ b → ∀ x ∈ G j, le' h x → (wiresOf gs (P x)).getD out false = false) →
      ∃ t h' ρ W, a ≤ t ∧ t < b ∧ h' ∈ G t ∧ le' h h' ∧ W.length ≤ cnt gs ∧
        (∀ i ∈ W, i < m + gs.length) ∧
        (∀ x, le' h' x → (wiresOf gs (P x)).getD out false = true →
          Mv ρ m out W gs (P x) = true) ∧
        (∀ x ∈ G (t + 1), le' h' x → Mv ρ m out W gs (P x) = false) := by
  intro gs
  induction gs with
  | nil =>
    intro P m _ _ _ a b h hab hh hC
    simp only [cnt, List.filter_nil, List.length_nil, pow_zero] at hab
    refine ⟨a, h, fun _ => false, [], le_rfl, by omega, hh, fun _ hi => hi, by simp, by simp,
      ?_, ?_⟩
    · intro x _ hx
      simpa [Mv, replG] using hx
    · intro x hx hle
      have := hC (a + 1) (by omega) (by omega) x hx hle
      simpa [Mv, replG] using this
  | cons g gs ih =>
    intro P m hops hlen hmono a b h hab hh hC
    have hg := hops g List.mem_cons_self
    have hops' : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    by_cases hnot : g.op = GateOp.not
    ·
      have hcnt : cnt (g :: gs) = cnt gs + 1 := by
        simp [cnt, hnot, GateOp.eval]
      rw [hcnt] at hab ⊢
      rw [pow_succ] at hab
      set c := cnt gs
      let f : (Fin n → Bool) → Bool := fun x => (g.inputs.map fun i => (P x).getD i false).headD false
      have hfm : ∀ x y, le' x y → f x = true → f y = true :=
        fun x y hxy => head_mono _ _ _ (hmono x y hxy)
      have hstep : ∀ x, step (P x) g = P x ++ [!(f x)] := fun x => step_not g hnot (P x)
      by_cases hB : ∃ j, a ≤ j ∧ j + 2 ^ c ≤ b ∧ ∃ x0 ∈ G j, le' h x0 ∧ f x0 = true
      · obtain ⟨j, haj, hjb, x0, hx0, hhx0, hfx0⟩ := hB
        obtain ⟨t, h', ρ, W, hjt, htb, hh', hx0h', hW, hWi, hA, hBB⟩ :=
          ih (fun x => P x ++ [false]) (m + 1) hops' (fun x => by simp [hlen])
            (fun x y hxy => LE'_snoc _ _ _ _ (hmono x y hxy) (by rw [hlen, hlen]) (fun h => h))
            j b x0 hjb hx0 (by
              intro j' hj1 hj2 x hx hle
              have hfx : f x = true := hfm _ _ hle hfx0
              have := hC j' (by omega) hj2 x hx (fun i hi => hle i (hhx0 i hi))
              rw [wiresOf_cons, hstep, hfx] at this
              simpa using this)
        refine ⟨t, h', Function.update ρ m false, W, by omega, htb, hh',
          fun i hi => hx0h' i (hhx0 i hi), by omega, fun i hi => by
            have := hWi i hi; simp at this ⊢; omega, ?_, ?_⟩
        · intro x hle hx
          rw [Mv_cons_not _ _ _ _ _ _ _ hnot]
          have hfx : f x = true := hfm _ _ (fun i hi => hle i (hx0h' i hi)) hfx0
          rw [wiresOf_cons, hstep, hfx] at hx
          exact hA x hle (by simpa using hx)
        · intro x hx hle
          rw [Mv_cons_not _ _ _ _ _ _ _ hnot]
          exact hBB x hx hle
      · push Not at hB
        have hA0 : ∀ j, a ≤ j → j + 2 ^ c ≤ b → ∀ x ∈ G j, le' h x → f x = false := by
          intro j h1 h2 x hx hle
          have := hB j h1 h2 x hx hle
          simpa using this
        obtain ⟨t, h', ρ, W, hat, htb, hh', hhh', hW, hWi, hA, hBB⟩ :=
          ih (fun x => P x ++ [true]) (m + 1) hops' (fun x => by simp [hlen])
            (fun x y hxy => LE'_snoc _ _ _ _ (hmono x y hxy) (by rw [hlen, hlen]) (fun h => h))
            a (b - 2 ^ c) h (by omega) hh (by
              intro j hj1 hj2 x hx hle
              have hfx : f x = false := hA0 j hj1 (by omega) x hx hle
              have := hC j hj1 (by omega) x hx hle
              rw [wiresOf_cons, hstep, hfx] at this
              simpa using this)
        obtain ⟨I, hIl, hIm, hIf⟩ := pickW g.inputs m
        have hfI : ∀ x, f x = I.any (fun i =>
            (wiresOf (replG ρ (m + 1) gs) (P x ++ [true])).getD i false) := by
          intro x
          refine hIf (P x) (hlen x) _ (fun i hi => ?_)
          rw [wiresOf_prefix _ _ i (by simp [hlen]; omega)]
          exact getD_snoc _ _ _ (by rw [hlen]; exact hi)
        refine ⟨t, h', Function.update ρ m true, I ++ W, hat, by omega, hh', hhh',
          by simp; omega, fun i hi => ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hi with hi | hi
          · have := hIm i hi; simp; omega
          · have := hWi i hi; simp at this ⊢; omega
        · intro x hle hx
          rw [Mv_cons_not _ _ _ _ _ _ _ hnot, Mv_append, ← hfI x]
          cases hfx : f x
          · rw [wiresOf_cons, hstep, hfx] at hx
            rw [hA x hle (by simpa using hx)]
            rfl
          · simp
        · intro x hx hle
          rw [Mv_cons_not _ _ _ _ _ _ _ hnot, Mv_append, ← hfI x, hBB x hx hle,
            hA0 (t + 1) (by omega) (by omega) x hx (fun i hi => hle i (hhh' i hi))]
          rfl
    ·
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        rcases hg with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 hnot
      have hcnt : cnt (g :: gs) = cnt gs := by
        rcases hop with h1 | h1 <;> simp [cnt, h1, GateOp.eval]
      rw [hcnt] at hab ⊢
      obtain ⟨t, h', ρ, W, hat, htb, hh', hhh', hW, hWi, hA, hBB⟩ :=
        ih (fun x => step (P x) g) (m + 1) hops' (fun x => by simp [step, hlen])
          (fun x y hxy => LE'_snoc _ _ _ _ (hmono x y hxy) (by rw [hlen, hlen])
            (gate_mono g hop _ _ (hmono x y hxy)))
          a b h hab hh (fun j h1 h2 x hx hle => hC j h1 h2 x hx hle)
      refine ⟨t, h', ρ, W, hat, htb, hh', hhh', hW, fun i hi => by
        have := hWi i hi; simp at this ⊢; omega, ?_, ?_⟩
      · intro x hle hx
        rw [Mv_cons_mono _ _ _ _ _ _ _ hop]
        exact hA x hle hx
      · intro x hx hle
        rw [Mv_cons_mono _ _ _ _ _ _ _ hop]
        exact hBB x hx hle

lemma addOrs_eval (n : ℕ) (x : List Bool) (hx : x.length = n) (W : List ℕ) :
    ∀ C : Circuit, (∀ i ∈ W, i < n + C.gates.length) →
      (addOrs n C W).eval x = (C.eval x || W.any (fun i => (C.wires x).getD i false)) := by
  induction W with
  | nil => intro C _; simp [addOrs]
  | cons i W ih =>
    intro C hW
    simp only [addOrs]
    have hlenw : (C.wires x).length = n + C.gates.length := by
      have : ∀ (gs : List Gate) (w : List Bool), (wiresOf gs w).length = w.length + gs.length := by
        intro gs
        induction gs with
        | nil => intro w; simp [wiresOf]
        | cons g gs ih2 => intro w; rw [wiresOf_cons, ih2]; simp [step]; omega
      exact (this C.gates x).trans (by rw [hx])
    have hw' : (Circuit.wires ⟨C.gates ++ [⟨GateOp.or, [C.output, i]⟩], n + C.gates.length⟩ x)
        = C.wires x ++ [C.eval x || (C.wires x).getD i false] := by
      simp [Circuit.wires, List.foldl_append, GateOp.eval, Circuit.eval]
    rw [ih _ (fun j hj => by have := hW j (List.mem_cons_of_mem _ hj); simp; omega)]
    have hev : Circuit.eval ⟨C.gates ++ [⟨GateOp.or, [C.output, i]⟩], n + C.gates.length⟩ x
        = (C.eval x || (C.wires x).getD i false) := by
      simp only [Circuit.eval, hw']
      rw [← hlenw]
      simp [List.getD_eq_getElem?_getD]
    rw [hev, hw']
    have hj : ∀ j ∈ W, (C.wires x ++ [C.eval x || (C.wires x).getD i false]).getD j false
        = (C.wires x).getD j false :=
      fun j hj => getD_snoc _ _ _ (by rw [hlenw]; exact hW j (List.mem_cons_of_mem _ hj))
    have hany : W.any (fun j => (C.wires x ++ [C.eval x || (C.wires x).getD i false]).getD j false)
        = W.any (fun j => (C.wires x).getD j false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨j, hjW, hjv⟩; exact ⟨j, hjW, by rw [← hj j hjW]; exact hjv⟩
      · rintro ⟨j, hjW, hjv⟩; exact ⟨j, hjW, by rw [hj j hjW]; exact hjv⟩
    rw [hany]
    simp only [List.any_cons, Bool.or_assoc]

lemma addOrs_size (n : ℕ) (W : List ℕ) : ∀ C : Circuit, (addOrs n C W).size = C.size + W.length := by
  induction W with
  | nil => intro C; simp [addOrs]
  | cons i W ih =>
    intro C; simp only [addOrs]; rw [ih]; simp [Circuit.size]; omega

lemma addOrs_mono (n : ℕ) (W : List ℕ) : ∀ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    PEqualNP.MetaComplexity.Monotone2 (addOrs n C W) := by
  induction W with
  | nil => intro C h; simpa [addOrs] using h
  | cons i W ih =>
    intro C h
    simp only [addOrs]
    apply ih
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h g hg
    · simp at hg; subst hg; simp

lemma replG_mono (ρ : ℕ → Bool) (gs : List Gate) : ∀ k,
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ g ∈ replG ρ k gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs with
  | nil => intro k _ _ g hg; simp [replG] at hg
  | cons g gs ih =>
    intro k hops hin g' hg'
    simp only [replG, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · rcases hops g List.mem_cons_self with h1 | h1 | h1
      · simp only [rg, h1]; simp [hin g List.mem_cons_self]
      · simp only [rg, h1]; simp [hin g List.mem_cons_self]
      · simp only [rg, h1]; split_ifs <;> simp
    · exact ih (k + 1) (fun g h => hops g (List.mem_cons_of_mem _ h))
        (fun g h => hin g (List.mem_cons_of_mem _ h)) g' hg'

end PEqualNP.Outside.L_clb_813_aux

open PEqualNP.Outside.L_clb_813_aux in
theorem PEqualNP.Outside.L_clb_813 : (
  ∀ (n L s T : ℕ) (H : Fin (L + 1) → Set (Fin n → Bool)) (C : PEqualNP.CircuitLowerBounds.Circuit),
    2 ^ T ≤ L →
    (∀ t : Fin L, H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ⊆ H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) →
    (fun _ : Fin n => false) ∈ H 0 →
    (∀ (t : Fin (L + 1)) (x : Fin n → Bool), x ∈ H t → C.eval (List.ofFn x) = false) →
    PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s →
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
    ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit),
      h ∈ H ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ∧
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T ∧
      (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) →
        C.eval (List.ofFn x) = true → M.eval (List.ofFn x) = true) ∧
      (∀ x : Fin n → Bool, x ∈ H ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ →
        (∀ i : Fin n, h i = true → x i = true) → M.eval (List.ofFn x) = false)
  ) := by
  intro n L s T H C hL _ h0 hC hfan hsize hT
  let G : ℕ → Set (Fin n → Bool) := fun j => if hj : j < L + 1 then H ⟨j, hj⟩ else ∅
  have hG : ∀ j (hj : j < L + 1), G j = H ⟨j, hj⟩ := fun j hj => dite_eq_left hj
  have hops : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not := by
    intro g hg
    have := (hfan g hg).1
    simpa using this
  have hcnt : cnt C.gates ≤ T := hT
  have hpow : 0 + 2 ^ cnt C.gates ≤ L := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hcnt
    omega
  obtain ⟨t, h', ρ, W, -, htL, hh', -, hW, hWi, hA, hB⟩ :=
    key G C.output C.gates (fun x => List.ofFn x) n hops (fun x => by simp)
      (fun x y hxy i hi => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hi ⊢
        by_cases hin : i < n
        · simp [hin] at hi ⊢; exact hxy _ hi
        · simp [hin] at hi)
      0 L (fun _ => false) hpow (by rw [hG 0 (by omega)]; exact h0)
      (fun j _ hj x hx _ => by
        rw [hG j (by omega)] at hx
        exact hC _ x hx)
  let M0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨replG ρ n C.gates, C.output⟩
  have hWi' : ∀ i ∈ W, i < n + M0.gates.length := by
    intro i hi; rw [replG_length]; exact hWi i hi
  refine ⟨⟨t, htL⟩, h', addOrs n M0 W, by rw [← hG t (by omega)]; exact hh', ?_, ?_, ?_, ?_⟩
  · apply addOrs_mono
    intro g hg
    exact replG_mono ρ C.gates n hops (fun g hg => (hfan g hg).2) g hg
  · rw [addOrs_size]
    simp only [M0, PEqualNP.CircuitLowerBounds.Circuit.size, replG_length]
    exact Nat.add_le_add hsize (hW.trans hcnt)
  · intro x hle hx
    rw [addOrs_eval n _ (by simp) W M0 hWi']
    exact hA x hle hx
  · intro x hx hle
    rw [addOrs_eval n _ (by simp) W M0 hWi']
    exact hB x (by rw [hG (t + 1) (by omega)]; exact hx) hle
