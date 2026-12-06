import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171468_aux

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

theorem V_block (G : List Gate) (x : List Bool) : ∀ (H : List Gate),
    (∀ g ∈ H, ∀ i ∈ g.inputs, i < x.length + G.length) →
    ∀ t (ht : t < H.length), V (G ++ H) x (x.length + G.length + t) =
      H[t].op.eval (H[t].inputs.map (V G x)) := by
  intro H
  induction H using List.reverseRecOn with
  | nil => intro _ t ht; simp at ht
  | append_singleton H h ih =>
    intro hH t ht
    simp only [List.length_append, List.length_singleton] at ht
    rcases Nat.lt_or_ge t H.length with h1 | h1
    · rw [← List.append_assoc, V_stable _ _ _ _ (by simp; omega),
        ih (fun g hg => hH g (by simp [hg])) t h1, List.getElem_append_left h1]
    · have ht' : t = H.length := by omega
      subst ht'
      have := V_new (G ++ H) h x
      rw [List.length_append, ← Nat.add_assoc, List.append_assoc] at this
      rw [this, List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_singleton]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact V_stable _ _ _ _ (hH h (by simp) i hi)

def T (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => T f j + if f j then 2 ^ j else 0

theorem T_lt (f : ℕ → Bool) : ∀ j, T f j < 2 ^ j := by
  intro j
  induction j with
  | zero => simp [T]
  | succ j ih => simp only [T, pow_succ]; split_ifs <;> omega

theorem tableIndex_eq : ∀ (k : ℕ) (g : Fin k → Bool) (f : ℕ → Bool), (∀ i : Fin k, g i = f i) →
    PEqualNP.MetaComplexity.tableIndex g = T f k := by
  intro k
  induction k with
  | zero => intro g f _; simp [PEqualNP.MetaComplexity.tableIndex, T]
  | succ k ih =>
    intro g f h
    have := ih (fun i => g i.castSucc) f (fun i => h i.castSucc)
    unfold PEqualNP.MetaComplexity.tableIndex at this ⊢
    simp only at this
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [this, T, h (Fin.last k)]
    simp

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def lev (n xi : ℕ) (G : List Gate) (L : List ℕ) : List Gate × List ℕ :=
  (G ++ [⟨GateOp.not, [xi]⟩] ++ (L.map (fun a => ⟨GateOp.and, [a, n + G.length]⟩) ++
      L.map (fun a => ⟨GateOp.and, [a, xi]⟩)),
    List.range' (n + G.length + 1) (2 * L.length))

def decL (n off : ℕ) (G : List Gate) : ℕ → List Gate × List ℕ
  | 0 => (G ++ [⟨GateOp.and, []⟩], [n + G.length])
  | j + 1 => lev n (off + j) (decL n off G j).1 (decL n off G j).2

theorem decL_spec (x : List Bool) (n off : ℕ) (hn : x.length = n) (G : List Gate) :
    ∀ j, off + j ≤ n →
    (∃ H, (decL n off G j).1 = G ++ H ∧ H.length + 1 = 2 ^ (j + 1) + j ∧ ∀ g ∈ H, Ok g) ∧
    (decL n off G j).2.length = 2 ^ j ∧
    (∀ o ∈ (decL n off G j).2, o < n + (decL n off G j).1.length) ∧
    ∀ i < 2 ^ j, V (decL n off G j).1 x ((decL n off G j).2.getD i 0) =
      decide (i = T (fun b => x.getD (off + b) false) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨[⟨GateOp.and, []⟩], rfl, by simp, ?_⟩, by simp [decL], ?_, ?_⟩
    · intro g hg; simp at hg; subst hg; simp [Ok]
    · intro o ho; simp [decL] at ho; simp [ho, decL]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have := V_new G ⟨GateOp.and, []⟩ x
      simp only [decL, List.getD_cons_zero, hn] at this ⊢
      rw [this]; simp [T, GateOp.eval]
  | succ j ih =>
    intro hj
    obtain ⟨⟨H, e, l, ok⟩, len, bnd, val⟩ := ih (by omega)
    clear ih
    simp only [decL]
    generalize decL n off G j = p at e l ok len bnd val ⊢
    obtain ⟨G', L⟩ := p
    simp only at e l ok len bnd val ⊢
    have hxi : off + j < n := by omega
    refine ⟨⟨H ++ [⟨GateOp.not, [off + j]⟩] ++ (L.map (fun a => ⟨GateOp.and, [a, n + G'.length]⟩) ++
      L.map (fun a => ⟨GateOp.and, [a, off + j]⟩)), by simp [lev, e], ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [len, pow_succ]; omega
    · intro g hg
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg
      rcases hg with (hg | rfl) | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
      · exact ok g hg
      all_goals simp [Ok]
    · simp [lev, len, pow_succ]; omega
    · intro o ho
      simp only [lev, List.mem_range'] at ho
      obtain ⟨t, ht, rfl⟩ := ho
      simp [lev]; omega
    · intro i hi
      set xv := x.getD (off + j) false with hxv
      have hnot : V (G' ++ [⟨GateOp.not, [off + j]⟩]) x (n + G'.length) = !xv := by
        have := V_new G' ⟨GateOp.not, [off + j]⟩ x
        rw [hn] at this; rw [this]
        simp [GateOp.eval, V_input G' x (off + j) (by omega), hxv]
      have hblk := V_block (G' ++ [⟨GateOp.not, [off + j]⟩]) x
        (L.map (fun a => ⟨GateOp.and, [a, n + G'.length]⟩) ++
          L.map (fun a => ⟨GateOp.and, [a, off + j]⟩)) (by
          intro g hg i hi
          simp only [List.mem_append, List.mem_map] at hg
          rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
          · simp at hi; have := bnd a ha; simp; omega
          · simp at hi; have := bnd a ha; simp; omega)
      have hold : ∀ t (ht : t < L.length),
          V (G' ++ [⟨GateOp.not, [off + j]⟩]) x L[t] = decide (t = T (fun b => x.getD (off + b) false) j) := by
        intro t ht
        rw [V_stable _ _ _ _ (by rw [hn]; exact bnd _ (List.getElem_mem _)), ← val t (by omega),
          List.getD_eq_getElem _ _ ht]
      have hT := T_lt (fun b => x.getD (off + b) false) j
      simp only [lev]
      rw [List.getD_eq_getElem _ _ (by simp [len]; omega), List.getElem_range']
      have key := hblk i (by simp [len]; omega)
      simp only [List.length_append, List.length_singleton, hn] at key
      simp only [List.append_assoc] at key ⊢
      rw [show n + G'.length + 1 + 1 * i = n + (G'.length + 1) + i by omega, key]
      rcases Nat.lt_or_ge i L.length with h1 | h1
      · rw [List.getElem_append_left (by simpa using h1)]
        simp only [List.getElem_map, List.map_cons, List.map_nil]
        rw [hold i h1, hnot]
        simp only [T, ← hxv]
        generalize T (fun b => x.getD (off + b) false) j = tj at hT ⊢
        cases xv <;> simp [GateOp.eval] <;> omega
      · rw [List.getElem_append_right (by simpa using h1)]
        simp only [List.getElem_map, List.length_map, List.map_cons, List.map_nil]
        rw [hold _ (by simp [len, pow_succ] at hi ⊢; omega), V_input _ x (off + j) (by omega)]
        simp only [T, ← hxv]
        generalize T (fun b => x.getD (off + b) false) j = tj at hT ⊢
        cases xv <;> simp [GateOp.eval] <;> omega

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def rmap (N base : ℕ) (dm : ℕ → ℕ) (i : ℕ) : ℕ := if i < N then dm i else base + (i - N)

def remapG (N base : ℕ) (dm : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rmap N base dm)⟩

theorem read_r (P w : List Bool) (N base : ℕ) (dm : ℕ → ℕ) (hP : P.length = base)
    (hw : N ≤ w.length) (hdm : ∀ i < N, dm i < base)
    (hpre : ∀ i < N, P.getD (dm i) false = w.getD i false) (i : ℕ) :
    (P ++ w.drop N).getD (rmap N base dm i) false = w.getD i false := by
  unfold rmap
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by have := hdm i h; omega), hpre i h]
  · rw [List.getD_append_right _ _ _ _ (by omega), hP, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega

theorem remap_fold (P : List Bool) (N base : ℕ) (dm : ℕ → ℕ) (hP : P.length = base)
    (hdm : ∀ i < N, dm i < base) : ∀ (gs : List Gate) (w : List Bool), N ≤ w.length →
    (∀ i < N, P.getD (dm i) false = w.getD i false) →
    (gs.map (remapG N base dm)).foldl stepW (P ++ w.drop N) = P ++ (gs.foldl stepW w).drop N := by
  intro gs
  induction gs with
  | nil => intro w _ _; simp
  | cons g gs ih =>
    intro w hw hpre
    simp only [List.map_cons, List.foldl_cons]
    have h1 : stepW (P ++ w.drop N) (remapG N base dm g) = P ++ (stepW w g).drop N := by
      simp only [stepW, remapG, List.map_map, List.drop_append_of_le_length hw, List.append_assoc]
      congr 4
      apply List.map_congr_left
      intro i _
      exact read_r P w N base dm hP hw hdm hpre i
    rw [h1]
    apply ih
    · simp [stepW]; omega
    · intro i hi
      rw [hpre i hi]
      simp only [stepW]
      rw [List.getD_append _ _ _ _ (by omega)]

theorem wires_W (G : List Gate) (o : ℕ) (x : List Bool) : (Circuit.mk G o).wires x = W G x := rfl

end PEqualNP.Outside.L_meta_171468_aux

open PEqualNP.Outside.L_meta_171468_aux in
theorem PEqualNP.Outside.L_meta_171468 : (
  ∀ (k l s : ℕ) (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool),
    PEqualNP.Represents.RepSizeAtMost A s →
    PEqualNP.MetaComplexity.HasCircuitSize (k + l) (PEqualNP.Represents.adjFun A) (s + 2 * 2 ^ k + k + 2 * 2 ^ l + l)
  ) := by
  intro k l s A hA
  obtain ⟨C, hmono, hsize, hrep⟩ := hA
  open PEqualNP.CircuitLowerBounds in
  have hR := fun (x : List Bool) (hx : x.length = k + l) =>
    decL_spec x (k + l) 0 hx [] k (by omega)
  set R := decL (k + l) 0 [] k with hRdef
  have hQ := fun (x : List Bool) (hx : x.length = k + l) =>
    decL_spec x (k + l) k hx R.1 l (by omega)
  set Q := decL (k + l) k R.1 l with hQdef
  set base := k + l + Q.1.length with hbase
  set dm : ℕ → ℕ := fun i => if i < 2 ^ k then R.2.getD i 0 else Q.2.getD (i - 2 ^ k) 0 with hdmdef
  set N := 2 ^ k + 2 ^ l with hN
  obtain ⟨⟨H1, e1, l1, o1⟩, -, b1, -⟩ := hR (List.replicate (k + l) false) (by simp)
  obtain ⟨⟨H2, e2, l2, o2⟩, -, b2, -⟩ := hQ (List.replicate (k + l) false) (by simp)
  refine ⟨⟨Q.1 ++ C.gates.map (remapG N base dm), rmap N base dm C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g', hg', rfl⟩
    · rw [e2, e1] at hg
      simp only [List.nil_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact o1 g hg
      · exact o2 g hg
    · obtain ⟨h1, h2⟩ := hmono g' hg'
      refine ⟨?_, by simpa [remapG] using h2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
      simp only [remapG]
      rcases h1 with h | h <;> simp [h]
  · show (Q.1 ++ C.gates.map (remapG N base dm)).length ≤ _
    have hC : C.gates.length ≤ s := hsize
    have hQl : Q.1.length = H1.length + H2.length := by rw [e2, e1]; simp
    have pk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have pl : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
    simp only [List.length_append, List.length_map, hQl]
    omega
  · intro x'
    set x := List.ofFn x' with hxdef
    have hx : x.length = k + l := by simp [hxdef]
    obtain ⟨-, lenR, -, valR⟩ := hR x hx
    obtain ⟨-, lenQ, -, valQ⟩ := hQ x hx
    set u : Fin (2 ^ k) := Fin.ofNat (2 ^ k)
      (PEqualNP.MetaComplexity.tableIndex fun i : Fin k => x' (Fin.castAdd l i)) with hu
    set v : Fin (2 ^ l) := Fin.ofNat (2 ^ l)
      (PEqualNP.MetaComplexity.tableIndex fun j : Fin l => x' (Fin.natAdd k j)) with hv
    have hadj : PEqualNP.Represents.adjFun A x' = A u v := rfl
    rw [hadj, ← hrep u v]
    set y := PEqualNP.Represents.oneEach u v with hy
    have hylen : y.length = N := by simp [hy, PEqualNP.Represents.oneEach, N]
    have huv : (u : ℕ) = T (fun b => x.getD (0 + b) false) k := by
      rw [hu, Fin.val_ofNat, tableIndex_eq k _ (fun b => x.getD (0 + b) false)]
      · exact Nat.mod_eq_of_lt (T_lt _ _)
      · intro i
        have hi : (i : ℕ) < k + l := by omega
        simp [hxdef, List.getD_eq_getElem?_getD, hi] <;> rfl
    have hvv : (v : ℕ) = T (fun b => x.getD (k + b) false) l := by
      rw [hv, Fin.val_ofNat, tableIndex_eq l _ (fun b => x.getD (k + b) false)]
      · exact Nat.mod_eq_of_lt (T_lt _ _)
      · intro i
        have hi : (i : ℕ) < k + l := by omega
        simp [hxdef, List.getD_eq_getElem?_getD, hi] <;> rfl
    have hQlen : Q.1.length = R.1.length + H2.length := by rw [e2]; simp
    have hdm : ∀ i < N, dm i < base := by
      intro i hi
      simp only [dm]
      split_ifs with h
      · have := b1 (R.2.getD i 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        omega
      · exact b2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have hpre : ∀ i < N, (W Q.1 x).getD (dm i) false = y.getD i false := by
      intro i hi
      show V Q.1 x (dm i) = _
      simp only [dm, hy, PEqualNP.Represents.oneEach]
      split_ifs with h
      · rw [e2, V_stable _ _ _ _ (by
          have := b1 (R.2.getD i 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
          omega), valR i h, List.getD_append _ _ _ _ (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, Fin.ext_iff, huv, h]
      · rw [valQ (i - 2 ^ k) (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
        have h' : i - 2 ^ k < 2 ^ l := by omega
        simp [List.getD_eq_getElem?_getD, Fin.ext_iff, hvv, h']
    have hW : (Circuit.mk (Q.1 ++ C.gates.map (remapG N base dm)) (rmap N base dm C.output)).wires x
        = (C.gates.map (remapG N base dm)).foldl stepW (W Q.1 x ++ y.drop N) := by
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
      simp only [Circuit.wires, List.foldl_append]
      rfl
    have hWl : (W Q.1 x).length = base := by rw [W_length, hx]
    have hCw : C.wires y = C.gates.foldl stepW y := rfl
    have hCl : N ≤ (C.wires y).length := by
      rw [show C.wires y = W C.gates y from rfl, W_length]; omega
    unfold Circuit.eval
    rw [hW, remap_fold (W Q.1 x) N base dm hWl hdm C.gates y (by omega) hpre, ← hCw]
    exact read_r _ _ N base dm hWl hCl hdm (by
      intro i hi
      rw [hpre i hi]
      exact (V_input C.gates y i (by omega)).symm) C.output

