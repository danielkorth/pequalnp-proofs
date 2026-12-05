import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24607_aux

open PEqualNP.UniformTemplate

def shift (s : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (i + s) (k + s)
  | .or i k => .or (i + s) (k + s)
  | .not i => .not (i + s)
  | .ex a i => .ex a (i + s)
  | .prev i => .prev (i + s)

def comb (A B : List Rule) : List Rule :=
  A ++ B.map (shift A.length) ++ [.and A.length (A.length + B.length)]

def Good (d : ℕ) : Rule → Prop
  | .and i k | .or i k => 1 ≤ i ∧ 1 ≤ k
  | .ex _ i | .not i => 1 ≤ i
  | .prev i => 1 ≤ i ∧ i ≤ d
  | _ => True

abbrev grow (n r m : ℕ) (prv cur : List Nat) (rules : List Rule) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur

theorem grow_length (n r m : ℕ) (prv cur : List ℕ) (R : List Rule) :
    (grow n r m prv cur R).length = cur.length + R.length := by
  induction R generalizing cur with
  | nil => simp
  | cons rl R ih =>
    show (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) R).length = _
    rw [ih]; simp; omega

theorem round_length (n r m : ℕ) (R : List Rule) (prv : List ℕ) :
    (round n r m R prv).length = R.length := by
  exact (grow_length n r m prv [] R).trans (by simp)

theorem iter_length (n r m : ℕ) (R : List Rule) (k : ℕ) (s : List ℕ) (h : s.length = R.length) :
    (iter n r m R k s).length = R.length := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (round_length n r m R s)

theorem grow_append (n r m : ℕ) (prv cur : List ℕ) (R S : List Rule) :
    grow n r m prv cur (R ++ S) = grow n r m prv (grow n r m prv cur R) S := by
  simp [grow, List.foldl_append]

theorem getRel_append_left {l x : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    getRel (l ++ x) i = getRel l i := by
  simp only [getRel, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : i - 1 < l.length)]

theorem getRel_append_right {l x : List ℕ} {i : ℕ} (h1 : 1 ≤ i) :
    getRel (l ++ x) (i + l.length) = getRel x i := by
  simp only [getRel, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  congr 2; omega

theorem eval_prv (n r m : ℕ) (p q cur : List ℕ) (rl : Rule)
    (h : ∀ i, rl = .prev i → getRel p i = getRel q i) :
    evalRule n r m p cur rl = evalRule n r m q cur rl := by
  cases rl <;> simp only [evalRule]
  exact h _ rfl

theorem grow_prv (n r m : ℕ) (p q cur : List ℕ) (R : List Rule)
    (h : ∀ rl ∈ R, ∀ i, rl = .prev i → getRel p i = getRel q i) :
    grow n r m p cur R = grow n r m q cur R := by
  induction R generalizing cur with
  | nil => rfl
  | cons rl R ih =>
    show grow n r m p (cur ++ [evalRule n r m p cur rl]) R =
      grow n r m q (cur ++ [evalRule n r m q cur rl]) R
    rw [eval_prv n r m p q cur rl (h rl (by simp))]
    exact ih _ (fun rl' h' => h rl' (by simp [h']))

theorem eval_shift (n r m : ℕ) (prv pB cA x : List ℕ) (rl : Rule)
    (hg : Good pB.length rl)
    (hp : ∀ i, 1 ≤ i → i ≤ pB.length → getRel prv (i + cA.length) = getRel pB i) :
    evalRule n r m prv (cA ++ x) (shift cA.length rl) = evalRule n r m pB x rl := by
  cases rl <;> simp only [shift, evalRule, Good] at hg ⊢
  · rw [getRel_append_right hg.1, getRel_append_right hg.2]
  · rw [getRel_append_right hg.1, getRel_append_right hg.2]
  · rw [getRel_append_right hg]
  · rw [getRel_append_right hg]
  · exact hp _ hg.1 hg.2

theorem grow_shift (n r m : ℕ) (prv pB cA x : List ℕ) (B : List Rule)
    (hg : ∀ rl ∈ B, Good pB.length rl)
    (hp : ∀ i, 1 ≤ i → i ≤ pB.length → getRel prv (i + cA.length) = getRel pB i) :
    grow n r m prv (cA ++ x) (B.map (shift cA.length)) = cA ++ grow n r m pB x B := by
  induction B generalizing x with
  | nil => rfl
  | cons rl B ih =>
    show grow n r m prv (cA ++ x ++ [evalRule n r m prv (cA ++ x) (shift cA.length rl)])
        (B.map (shift cA.length)) = cA ++ grow n r m pB (x ++ [evalRule n r m pB x rl]) B
    rw [eval_shift n r m prv pB cA x rl (hg rl (by simp)) hp, List.append_assoc]
    exact ih _ (fun rl' h' => hg rl' (by simp [h']))

theorem round_comb (n r m : ℕ) (A B : List Rule) (pA pB : List ℕ) (z : ℕ)
    (hA : ∀ rl ∈ A, Good A.length rl) (hB : ∀ rl ∈ B, Good B.length rl)
    (hla : pA.length = A.length) (hlb : pB.length = B.length)
    (ha : 1 ≤ A.length) (hb : 1 ≤ B.length) :
    round n r m (comb A B) (pA ++ pB ++ [z]) =
      round n r m A pA ++ round n r m B pB ++
        [getRel (round n r m A pA) A.length &&& getRel (round n r m B pB) B.length] := by
  have e1 : round n r m (comb A B) (pA ++ pB ++ [z]) =
      grow n r m (pA ++ pB ++ [z]) [] (comb A B) := rfl
  rw [e1, comb, grow_append, grow_append]
  have e2 : grow n r m (pA ++ pB ++ [z]) [] A = round n r m A pA := by
    apply grow_prv
    intro rl hrl i hi; subst hi
    have := hA _ hrl; simp only [Good] at this
    rw [List.append_assoc, getRel_append_left this.1 (by omega)]
  rw [e2]
  have e3 := grow_shift n r m (pA ++ pB ++ [z]) pB (round n r m A pA) [] B
    (by rw [hlb]; exact hB) (by
      intro i h1 h2
      rw [round_length, List.append_assoc, ← hla, getRel_append_right h1,
        getRel_append_left h1 h2])
  rw [round_length, List.append_nil] at e3
  rw [e3]
  change round n r m A pA ++ round n r m B pB ++ [evalRule n r m (pA ++ pB ++ [z])
    (round n r m A pA ++ round n r m B pB) (.and A.length (A.length + B.length))] = _
  simp only [evalRule]
  have hl := round_length n r m A pA
  rw [getRel_append_left ha (by omega),
    show A.length + B.length = B.length + (round n r m A pA).length by omega,
    getRel_append_right hb]

theorem iter_comb (n r m : ℕ) (A B : List Rule)
    (hA : ∀ rl ∈ A, Good A.length rl) (hB : ∀ rl ∈ B, Good B.length rl)
    (ha : 1 ≤ A.length) (hb : 1 ≤ B.length) (k : ℕ) :
    ∀ (pA pB : List ℕ) (z : ℕ), pA.length = A.length → pB.length = B.length →
    iter n r m (comb A B) (k+1) (pA ++ pB ++ [z]) =
      iter n r m A (k+1) pA ++ iter n r m B (k+1) pB ++
        [getRel (iter n r m A (k+1) pA) A.length &&& getRel (iter n r m B (k+1) pB) B.length] := by
  induction k with
  | zero =>
    intro pA pB z hla hlb
    simp only [iter]
    exact round_comb n r m A B pA pB z hA hB hla hlb ha hb
  | succ k ih =>
    intro pA pB z hla hlb
    rw [iter, round_comb n r m A B pA pB z hA hB hla hlb ha hb,
      ih _ _ _ (round_length _ _ _ _ _) (round_length _ _ _ _ _)]
    rfl

def Bd (N : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ N

theorem getRel_lt {N : ℕ} {l : List ℕ} (h : Bd N l) (i : ℕ) : getRel l i < 2 ^ N := by
  simp only [getRel, List.getD_eq_getElem?_getD]
  cases hx : l[i-1]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)

private theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]; simp; omega

theorem eval_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : Bd (n ^ r) prv) (hc : Bd (n ^ r) cur) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl <;> simp only [evalRule]
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact Nat.and_lt_two_pow _ (getRel_lt hc _)
  · exact Nat.or_lt_two_pow (getRel_lt hc _) (getRel_lt hc _)
  · exact maskOf_lt _ _
  · exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (getRel_lt hc _)
  · exact getRel_lt hp _

theorem grow_bd (n r m : ℕ) (prv cur : List ℕ) (R : List Rule)
    (hp : Bd (n ^ r) prv) (hc : Bd (n ^ r) cur) : Bd (n ^ r) (grow n r m prv cur R) := by
  induction R generalizing cur with
  | nil => exact hc
  | cons rl R ih =>
    apply ih
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hc x hx
    · subst hx; exact eval_lt n r m prv cur rl hp hc

theorem iter_bd (n r m : ℕ) (R : List Rule) (k : ℕ) (s : List ℕ) (h : Bd (n ^ r) s) :
    Bd (n ^ r) (iter n r m R k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (grow_bd n r m s [] R h (by simp [Bd]))

theorem and_full {N x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N) :
    (x &&& y == 2 ^ N - 1) = ((x == 2 ^ N - 1) && (y == 2 ^ N - 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true]
  constructor
  · intro h
    have h1 : x &&& y ≤ x := Nat.and_le_left
    have h2 : x &&& y ≤ y := Nat.and_le_right
    omega
  · rintro ⟨rfl, rfl⟩; exact Nat.and_self _

theorem wfAux_append (r d : ℕ) (o : Bool) (j : ℕ) (L1 L2 : List Rule) :
    wfAux r d o j (L1 ++ L2) = (wfAux r d o j L1 && wfAux r d o (j + L1.length) L2) := by
  induction L1 generalizing j with
  | nil => simp [wfAux]
  | cons rl L ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + (L.length + 1) = j + 1 + L.length by omega]

theorem wfAux_mono (r d d' : ℕ) (o : Bool) (j : ℕ) (L : List Rule) (hd : d ≤ d')
    (h : wfAux r d o j L = true) : wfAux r d' o j L = true := by
  induction L generalizing j with
  | nil => rfl
  | cons rl L ih =>
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    have h1 := h.1
    cases rl <;> simp_all
    omega

theorem wfAux_shift (r b d s : ℕ) (o : Bool) (j : ℕ) (L : List Rule) (hd : b + s ≤ d)
    (h : wfAux r b o j L = true) : wfAux r d o (j + s) (L.map (shift s)) = true := by
  induction L generalizing j with
  | nil => rfl
  | cons rl L ih =>
    simp only [wfAux, Bool.and_eq_true, List.map_cons] at h ⊢
    refine ⟨?_, by rw [show j + s + 1 = j + 1 + s by omega]; exact ih _ h.2⟩
    have h1 := h.1
    cases rl <;> simp_all [shift] <;> omega

theorem wfAux_good (r d : ℕ) (o : Bool) (j : ℕ) (L : List Rule)
    (h : wfAux r d o j L = true) : ∀ rl ∈ L, Good d rl := by
  induction L generalizing j with
  | nil => simp
  | cons rl L ih =>
    simp only [wfAux, Bool.and_eq_true] at h
    intro rl' hrl'
    simp only [List.mem_cons] at hrl'
    rcases hrl' with rfl | hrl'
    · have h1 := h.1
      cases rl' <;> simp_all [Good]
    · exact ih _ h.2 rl' hrl'

end PEqualNP.Outside.L_lib_24607_aux

open PEqualNP.Outside.L_lib_24607_aux in
theorem PEqualNP.Outside.L_lib_24607 : (
  ∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true →
    let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
      ∀ k : ℕ, T.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
    ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ A.length + B.length + 1 ∧
      ∀ n m : ℕ, 1 ≤ n → steady n m A → steady n m B →
        steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = (PEqualNP.UniformTemplate.answer n r m A && PEqualNP.UniformTemplate.answer n r m B)
  ) := by
  intro r o A B hA hB steady
  simp only [UniformTemplate.WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hA hB
  have ha : 1 ≤ A.length := List.length_pos_iff.mpr hA.1
  have hb : 1 ≤ B.length := List.length_pos_iff.mpr hB.1
  have gA := wfAux_good _ _ _ _ _ hA.2
  have gB := wfAux_good _ _ _ _ _ hB.2
  have hCl : (comb A B).length = A.length + B.length + 1 := by simp [comb]; omega
  refine ⟨comb A B, ?_, hCl.le, ?_⟩
  · simp only [UniformTemplate.WellFormed, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    refine ⟨by simp [comb], ?_⟩
    rw [hCl, comb, wfAux_append, wfAux_append, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨wfAux_mono _ _ _ _ _ _ (by omega) hA.2, ?_⟩, ?_⟩
    · simpa using wfAux_shift r B.length _ A.length o 0 B (by omega) hB.2
    · simp [UniformTemplate.wfAux]; omega
  · intro n m hn sA sB
    have hN : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn
    have key : ∀ k, (comb A B).length * n ^ r ≤ k →
        (UniformTemplate.getRel (UniformTemplate.iter n r m (comb A B) k
          ((comb A B).map fun _ => 0)) (comb A B).length == 2 ^ (n ^ r) - 1) =
        (UniformTemplate.answer n r m A && UniformTemplate.answer n r m B) := by
      intro k hk
      have h1 := Nat.mul_le_mul (show 1 ≤ (comb A B).length by omega) hN
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hz : (comb A B).map (fun _ => 0) =
          A.map (fun _ => 0) ++ B.map (fun _ => 0) ++ [0] := by
        simp only [comb, List.map_append, List.map_map, List.map_cons, List.map_nil]; rfl
      rw [hz, iter_comb n r m A B gA gB ha hb k _ _ _ (by simp) (by simp)]
      have lA := iter_length n r m A (k+1) (A.map fun _ => 0) (by simp)
      have lB := iter_length n r m B (k+1) (B.map fun _ => 0) (by simp)
      have bA := iter_bd n r m A (k+1) (A.map fun _ => 0) (by simp [Bd])
      have bB := iter_bd n r m B (k+1) (B.map fun _ => 0) (by simp [Bd])
      rw [hCl, show A.length + B.length + 1 = 1 + (UniformTemplate.iter n r m A (k + 1) (List.map (fun x => 0) A) ++
          UniformTemplate.iter n r m B (k + 1) (List.map (fun x => 0) B)).length by
          rw [List.length_append, lA, lB]; omega,
        getRel_append_right le_rfl]
      rw [show ∀ w : ℕ, UniformTemplate.getRel [w] 1 = w from fun _ => rfl,
        and_full (getRel_lt bA _) (getRel_lt bB _), sA (k+1) (by rw [hCl] at hk; nlinarith),
        sB (k+1) (by rw [hCl] at hk; nlinarith)]
    have hans : UniformTemplate.answer n r m (comb A B) =
        (UniformTemplate.answer n r m A && UniformTemplate.answer n r m B) :=
      key _ le_rfl
    exact ⟨fun k hk => (key k hk).trans hans.symm, hans⟩

