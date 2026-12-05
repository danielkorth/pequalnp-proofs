import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24656_aux

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def pack {n : ℕ} (x y : Fin n) : ℕ := x.val + n * y.val

theorem pack_lt {n : ℕ} (x y : Fin n) : pack x y < n ^ 2 := by
  calc
    _ < n * (y.val + 1) := by rw [Nat.mul_succ]; have := x.isLt; unfold pack; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ y.isLt

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    ∃ x y : Fin n, pack x y = t := by
  have hy : t / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_two] using ht)
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, hy⟩, Nat.mod_add_div ..⟩

@[local simp] theorem digit1 {n : ℕ} (x y : Fin n) : dig n (pack x y) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y : Fin n) : dig n (pack x y) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 1 v = pack v y := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 2 v = pack x v := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  simp [pack, Nat.mul_comm]

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 2 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 2 m s acc r])
    exact ⟨evalRule n 2 m s acc r :: tail, h.trans (by simp)⟩

theorem run_length (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    (run n m s rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [run]
  | cons r rs ih =>
    change (run _ _ _ rs (_ ++ [_])).length = _
    rw [ih]
    simp
    omega

def needed : Rule → ℕ
  | .and i j | .or i j => max (i - 1 + 1) (j - 1 + 1)
  | .not i | .ex _ i => i - 1 + 1
  | _ => 0

theorem eval_extend (n m : ℕ) (s l tail : List ℕ) (r : Rule) (h : needed r ≤ l.length) :
    evalRule n 2 m s l r = evalRule n 2 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def tmpl : List Rule :=
  [.lt 1 2, .E 1 2, .not 2, .and 1 3, .ex 1 4, .not 5, .lt 2 1, .and 3 7, .ex 2 8, .not 9,
   .and 6 7, .ex 2 11, .and 10 12]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : tmpl = tmpl.take (i - 1) ++ r :: tmpl.drop i)
    (len : (tmpl.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 2 m tmpl s
    getRel out i = evalRule n 2 m s out r := by
  let l := run n m s (tmpl.take (i - 1)) []
  let v := evalRule n 2 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 2 m tmpl s = run n m s (tmpl.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (tmpl.drop i) (l ++ [v])
  dsimp only
  rw [expand, ht, List.append_assoc]
  have he := eval_extend n m s l ([v] ++ tail) r (hl ▸ hr)
  rw [← he]
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y : Fin n) : Prop :=
  (getRel s i).testBit (pack x y) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section Bits
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 2 m s o (.prev j)) :
    Holds o i x y ↔ Holds s j x y := by
  unfold Holds
  rw [h]
  rfl

theorem bit_and (h : getRel o i = evalRule n 2 m s o (.and j k)) :
    Holds o i x y ↔ Holds o j x y ∧ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 2 m s o (.or j k)) :
    Holds o i x y ↔ Holds o j x y ∨ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 2 m s o (.not j)) :
    Holds o i x y ↔ ¬ Holds o j x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 2 m s o (.E 1 2)) :
    Holds o i x y ↔ adj m x y = true := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 2 m s o (.lt 2 1)) :
    Holds o i x y ↔ y < x := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 2 m s o (.eq 1 2)) :
    Holds o i x y ↔ x = y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 2 m s o (.ex 1 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j v y := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 2 m s o (.ex 2 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j x v := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace2]

theorem bit_lt12 (h : getRel o i = evalRule n 2 m s o (.lt 1 2)) :
    Holds o i x y ↔ x < y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq11 (h : getRel o i = evalRule n 2 m s o (.eq 1 1)) :
    Holds o i x y ↔ True := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

end Bits

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y : Fin n) :=
  Holds (UniformTemplate.round n 2 m tmpl s) i x y

section Rows
variable {n m : ℕ} {s : List ℕ} {x y : Fin n}

theorem row1 : Mark m s 1 x y ↔ x < y :=
  bit_lt12 (row_eq n m s 1 (.lt 1 2) rfl rfl (by decide))
theorem row2 : Mark m s 2 x y ↔ adj m x y = true :=
  bit_edge (row_eq n m s 2 (.E 1 2) rfl rfl (by decide))
theorem row3 : Mark m s 3 x y ↔ ¬ Mark m s 2 x y :=
  bit_not (row_eq n m s 3 (.not 2) rfl rfl (by decide))
theorem row4 : Mark m s 4 x y ↔ Mark m s 1 x y ∧ Mark m s 3 x y :=
  bit_and (row_eq n m s 4 (.and 1 3) rfl rfl (by decide))
theorem row5 : Mark m s 5 x y ↔ ∃ v : Fin n, Mark m s 4 v y :=
  bit_ex1 (row_eq n m s 5 (.ex 1 4) rfl rfl (by decide))
theorem row6 : Mark m s 6 x y ↔ ¬ Mark m s 5 x y :=
  bit_not (row_eq n m s 6 (.not 5) rfl rfl (by decide))
theorem row7 : Mark m s 7 x y ↔ y < x :=
  bit_less (row_eq n m s 7 (.lt 2 1) rfl rfl (by decide))
theorem row8 : Mark m s 8 x y ↔ Mark m s 3 x y ∧ Mark m s 7 x y :=
  bit_and (row_eq n m s 8 (.and 3 7) rfl rfl (by decide))
theorem row9 : Mark m s 9 x y ↔ ∃ v : Fin n, Mark m s 8 x v :=
  bit_ex2 (row_eq n m s 9 (.ex 2 8) rfl rfl (by decide))
theorem row10 : Mark m s 10 x y ↔ ¬ Mark m s 9 x y :=
  bit_not (row_eq n m s 10 (.not 9) rfl rfl (by decide))
theorem row11 : Mark m s 11 x y ↔ Mark m s 6 x y ∧ Mark m s 7 x y :=
  bit_and (row_eq n m s 11 (.and 6 7) rfl rfl (by decide))
theorem row12 : Mark m s 12 x y ↔ ∃ v : Fin n, Mark m s 11 x v :=
  bit_ex2 (row_eq n m s 12 (.ex 2 11) rfl rfl (by decide))
theorem row13 : Mark m s 13 x y ↔ Mark m s 10 x y ∧ Mark m s 12 x y :=
  bit_and (row_eq n m s 13 (.and 10 12) rfl rfl (by decide))

end Rows

theorem adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem iter_round (n m : ℕ) : ∀ k s, ∃ s', iter n 2 m tmpl (k + 1) s = UniformTemplate.round n 2 m tmpl s' := by
  intro k
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (UniformTemplate.round n 2 m tmpl s)

theorem lead_fin {n m : ℕ} (x : Fin n) :
    (∀ u : ℕ, u < x.val → adj m u x = true) ↔ ¬ ∃ v : Fin n, v < x ∧ ¬ adj m v x = true := by
  constructor
  · rintro h ⟨v, hv, hn⟩
    exact hn (h v hv)
  · intro h u hu
    by_contra hc
    exact h ⟨⟨u, by omega⟩, hu, hc⟩

theorem main_bit {n m : ℕ} (s : List ℕ) (x y : Fin n) :
    Mark m s 13 x y ↔ (∀ u : ℕ, u < x.val → adj m u x = true) ∧
      ∃ b : ℕ, b < x.val ∧ ∀ u : ℕ, u < b → adj m u b = true := by
  simp only [row13, row10, row9, row8, row3, row2, row7, row12, row11, row6, row5, row4, row1]
  constructor
  · rintro ⟨h1, w, h2, hw⟩
    refine ⟨?_, w.val, hw, (lead_fin w).mpr (by simpa using h2)⟩
    intro u hu
    by_contra hc
    exact h1 ⟨⟨u, by omega⟩, by rwa [adj_comm], hu⟩
  · rintro ⟨hx, b, hb, hlb⟩
    refine ⟨?_, ⟨b, by omega⟩, ?_, hb⟩
    · rintro ⟨v, hv, hvx⟩
      exact hv (by rw [adj_comm]; exact hx v hvx)
    · have := (lead_fin (m := m) (⟨b, by omega⟩ : Fin n)).mp hlb
      simpa using this

end PEqualNP.Outside.L_lib_24656_aux

open PEqualNP.Outside.L_lib_24656_aux in
theorem PEqualNP.Outside.L_lib_24656 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.ex 2 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.and 10 12]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 13) t = true ↔
        lead (PEqualNP.UniformTemplate.dig n t 1) ∧ ∃ b : ℕ, b < (PEqualNP.UniformTemplate.dig n t 1) ∧ lead b)
  ) := by
  intro n m k hn hk T s lead t ht
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s', hs⟩ := iter_round n m k' (tmpl.map fun _ => 0)
  obtain ⟨x, y, rfl⟩ := pack_surj (by omega) ht
  have key := main_bit (m := m) s' x y
  unfold Mark Holds at key
  change (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m tmpl (k' + 1) (tmpl.map fun _ => 0)) 13).testBit (pack x y) = true ↔
    (∀ u : ℕ, u < PEqualNP.UniformTemplate.dig n (pack x y) 1 → PEqualNP.UniformTemplate.adj m u (PEqualNP.UniformTemplate.dig n (pack x y) 1) = true) ∧
      ∃ b : ℕ, b < PEqualNP.UniformTemplate.dig n (pack x y) 1 ∧ ∀ u : ℕ, u < b → PEqualNP.UniformTemplate.adj m u b = true
  rw [hs, digit1]
  exact key
