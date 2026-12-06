import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_171487_aux

open PEqualNP.CircuitLowerBounds

def stepG {α : Type} (d : α) (f : GateOp → List α → α) (w : List α) (g : Gate) : List α :=
  w ++ [f g.op (g.inputs.map fun i => w.getD i d)]

def rmap (N base : ℕ) (dm : ℕ → ℕ) (i : ℕ) : ℕ := if i < N then dm i else base + (i - N)

def remapG (N base : ℕ) (dm : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rmap N base dm)⟩

theorem read_r {α : Type} (d : α) (P w : List α) (N base : ℕ) (dm : ℕ → ℕ) (hP : P.length = base)
    (_hw : N ≤ w.length) (hdm : ∀ i < N, dm i < base)
    (hpre : ∀ i < N, P.getD (dm i) d = w.getD i d) (i : ℕ) :
    (P ++ w.drop N).getD (rmap N base dm i) d = w.getD i d := by
  unfold rmap
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by have := hdm i h; omega), hpre i h]
  · rw [List.getD_append_right _ _ _ _ (by omega), hP, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega

theorem remap_fold {α : Type} (d : α) (f : GateOp → List α → α) (P : List α) (N base : ℕ)
    (dm : ℕ → ℕ) (hP : P.length = base)
    (hdm : ∀ i < N, dm i < base) : ∀ (gs : List Gate) (w : List α), N ≤ w.length →
    (∀ i < N, P.getD (dm i) d = w.getD i d) →
    (gs.map (remapG N base dm)).foldl (stepG d f) (P ++ w.drop N)
      = P ++ (gs.foldl (stepG d f) w).drop N := by
  intro gs
  induction gs with
  | nil => intro w _ _; simp
  | cons g gs ih =>
    intro w hw hpre
    simp only [List.map_cons, List.foldl_cons]
    have h1 : stepG d f (P ++ w.drop N) (remapG N base dm g) = P ++ (stepG d f w g).drop N := by
      simp only [stepG, remapG, List.map_map, List.drop_append_of_le_length hw, List.append_assoc]
      congr 4
      apply List.map_congr_left
      intro i _
      exact read_r d P w N base dm hP hw hdm hpre i
    rw [h1]
    apply ih
    · simp [stepG]; omega
    · intro i hi
      rw [hpre i hi]
      simp only [stepG]
      rw [List.getD_append _ _ _ _ (by omega)]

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

theorem ex_J (e : ℕ) : ∃ j, e < j * (j + 1) / 2 :=
  ⟨e + 1, by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith⟩

def J (e : ℕ) : ℕ := Nat.find (ex_J e)

def dm (e : ℕ) : ℕ := J e - 1

theorem tri_succ (j : ℕ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ j =>
    have : (j + 1) * (j + 1 + 1) = (j + 1) * j + (j + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    simp

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem J_eq {a e : ℕ} (h1 : a * (a - 1) / 2 ≤ e) (h2 : e < a * (a - 1) / 2 + a) : J e = a := by
  apply le_antisymm
  · exact Nat.find_min' _ (show e < a * (a + 1) / 2 by rw [tri_succ]; exact h2)
  · by_contra hc
    push Not at hc
    have hs : e < J e * (J e + 1) / 2 := Nat.find_spec (ex_J e)
    have h3 : J e * (J e + 1) / 2 ≤ a * (a - 1) / 2 := by
      have := tri_mono (show J e + 1 ≤ a by omega)
      simpa [Nat.mul_comm] using this
    omega

theorem dm_lt {n e : ℕ} (hn : 1 ≤ n) (he : e < n * (n - 1) / 2) : dm e < n - 1 := by
  have hs : e < J e * (J e + 1) / 2 := Nat.find_spec (ex_J e)
  have h1 : 1 ≤ J e := by
    rcases Nat.eq_zero_or_pos (J e) with h | h
    · rw [h] at hs; simp at hs
    · exact h
  have h2 : J e ≤ n - 1 := Nat.find_min' _ (show e < (n - 1) * (n - 1 + 1) / 2 by
    rw [Nat.sub_add_cancel hn, Nat.mul_comm]; exact he)
  unfold dm; omega

theorem cnt (y : List Bool) :
    y.count true = ((Finset.range y.length).filter (fun t => y.getD t false = true)).card := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton y b ih =>
    rw [List.count_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have hfe : (Finset.range y.length).filter (fun t => (y ++ [b]).getD t false = true)
        = (Finset.range y.length).filter (fun t => y.getD t false = true) := by
      apply Finset.filter_congr
      intro t ht
      rw [Finset.mem_range] at ht
      rw [List.getD_append _ _ _ _ ht]
    have hb : (y ++ [b]).getD y.length false = b := by
      rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
    rw [hfe, hb]
    cases b
    · simp
    · simp [Finset.card_insert_of_notMem]

theorem clique_iff (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (y : List Bool) (hy : y.length = n - 1)
    (x : List Bool)
    (hx : ∀ i j : ℕ, i < j → j < n → x.getD (j * (j - 1) / 2 + i) false = y.getD (j - 1) false) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔ k - 1 ≤ y.count true := by
  rw [cnt, hy]
  set F := (Finset.range (n - 1)).filter (fun t => y.getD t false = true) with hF
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hne : S.Nonempty := by rw [← Finset.card_pos, hS]; omega
    set s0 := S.min' hne
    have hc : (S.erase s0).card = k - 1 := by rw [Finset.card_erase_of_mem (S.min'_mem hne), hS]
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun j : Fin n => (j : ℕ) - 1)
    · intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hlt : s0 < j := lt_of_le_of_ne (S.min'_le j hj'.2) (Ne.symm hj'.1)
      have hlt' : (s0 : ℕ) < (j : ℕ) := hlt
      have := hcl s0 (S.min'_mem hne) j hj'.2 hlt'
      rw [hx _ _ hlt' j.isLt] at this
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, hF]
      exact ⟨by omega, this⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_erase.mp ha
      have hb' := Finset.mem_erase.mp hb
      have h1 : s0 < a := lt_of_le_of_ne (S.min'_le a ha'.2) (Ne.symm ha'.1)
      have h2 : s0 < b := lt_of_le_of_ne (S.min'_le b hb'.2) (Ne.symm hb'.1)
      have h1' : (s0 : ℕ) < (a : ℕ) := h1
      have h2' : (s0 : ℕ) < (b : ℕ) := h2
      simp only at hab
      apply Fin.ext; omega
  · intro hle
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
    set S' : Finset ℕ := insert 0 (T.image (· + 1)) with hS'
    have hS'lt : ∀ a ∈ S', a < n := by
      intro a ha
      rw [hS', Finset.mem_insert, Finset.mem_image] at ha
      rcases ha with rfl | ⟨t, ht, rfl⟩
      · omega
      · have := hT ht
        rw [hF, Finset.mem_filter, Finset.mem_range] at this
        omega
    refine ⟨S'.attachFin hS'lt, ?_, ?_⟩
    · rw [Finset.card_attachFin, hS', Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun a b h => by simpa using h), hTc]
      omega
    · intro i _ j hj hij
      rw [Finset.mem_attachFin, hS', Finset.mem_insert, Finset.mem_image] at hj
      rcases hj with h0 | ⟨t, ht, ht'⟩
      · omega
      · rw [hx _ _ hij j.isLt, ← ht']
        have := hT ht
        rw [hF, Finset.mem_filter] at this
        simpa using this.2

end PEqualNP.Outside.L_meta_171487_aux

open PEqualNP.Outside.L_meta_171487_aux in
theorem PEqualNP.Outside.L_meta_171487 : (
  ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ k → k ≤ n →
    C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true} : Language Bool) (n * (n - 1) / 2) →
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit, P.gates.map (fun g => g.op) = C.gates.map (fun g => g.op) ∧
      P.depth (n - 1) ≤ C.depth (n * (n - 1) / 2) ∧
      P.Decides ({x : List Bool | k - 1 ≤ x.count true} : Language Bool) (n - 1)
  ) := by
  intro n k C hk hkn hC
  have hn : 1 ≤ n := le_trans hk hkn
  have hdm : ∀ i < n * (n - 1) / 2, dm i < n - 1 := fun i hi => dm_lt hn hi
  refine ⟨⟨C.gates.map (remapG (n * (n - 1) / 2) (n - 1) dm),
    rmap (n * (n - 1) / 2) (n - 1) dm C.output⟩, ?_, ?_, ?_⟩
  · simp [remapG, List.map_map, Function.comp_def]
  · apply le_of_eq
    unfold PEqualNP.CircuitLowerBounds.Circuit.depth PEqualNP.CircuitLowerBounds.Circuit.depths
    have key := remap_fold (0 : ℕ) (fun _ l => l.foldr max 0 + 1) (List.replicate (n - 1) 0)
      (n * (n - 1) / 2) (n - 1) dm (by simp) hdm C.gates (List.replicate (n * (n - 1) / 2) 0)
      (by simp) (by intro i hi; simp [List.getD_eq_getElem?_getD, hi, hdm i hi])
    rw [List.drop_eq_nil_of_le (by simp), List.append_nil] at key
    simp only
    show (List.foldl (stepG 0 (fun _ l => l.foldr max 0 + 1)) _ _).getD _ 0 =
      (List.foldl (stepG 0 (fun _ l => l.foldr max 0 + 1)) _ _).getD _ 0
    rw [key]
    apply read_r 0 _ _ _ _ dm (by simp)
      (by rw [fold_length]; simp) hdm
    intro i hi
    rw [fold_getD _ _ _ _ _ (by simp; exact hi)]
    simp [List.getD_eq_getElem?_getD, hi, hdm i hi]
  · intro y hy
    set N := n * (n - 1) / 2 with hN
    set x : List Bool := List.ofFn (fun r : Fin N => y.getD (dm r) false) with hxdef
    have hxl : x.length = N := by simp [hxdef]
    have hxg : ∀ i < N, x.getD i false = y.getD (dm i) false := by
      intro i hi
      simp [hxdef, List.getD_eq_getElem?_getD, hi]
    have hev : PEqualNP.CircuitLowerBounds.Circuit.eval
        ⟨C.gates.map (remapG N (n - 1) dm), rmap N (n - 1) dm C.output⟩ y = C.eval x := by
      have key := remap_fold false (fun op l => op.eval l) y N (n - 1) dm hy hdm C.gates x
        (by omega) (fun i hi => (hxg i hi).symm)
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at key
      unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
      show (List.foldl (stepG false (fun op l => op.eval l)) _ _).getD _ false =
        (List.foldl (stepG false (fun op l => op.eval l)) _ _).getD _ false
      rw [key]
      apply read_r false _ _ _ _ dm hy (by rw [fold_length]; omega) hdm
      intro i hi
      rw [fold_getD _ _ _ _ _ (by omega), hxg i hi]
    rw [hev, hC x hxl]
    apply clique_iff n k hk hkn y hy x
    intro i j hij hjn
    have hlt : j * (j - 1) / 2 + i < N := by
      have h3 : j * (j + 1) / 2 ≤ n * (n - 1) / 2 := by
        rw [show j * (j + 1) = (j + 1) * (j + 1 - 1) by simp [Nat.mul_comm]]
        exact tri_mono (show j + 1 ≤ n by omega)
      have h2 := tri_succ j
      rw [hN]; omega
    rw [hxg _ hlt]
    congr 2
    unfold dm
    rw [J_eq (a := j) (by omega) (by omega)]
