import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25069_aux

open PEqualNP.UniformTemplate

theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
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

theorem testBit_maskOf_of_lt {N t : ℕ} (p : ℕ → Bool) (ht : t < N) :
    Nat.testBit (maskOf N p) t = p t := by
  simp [testBit_maskOf, ht]

def pack (n : ℕ) (x y z : Fin n) : ℕ :=
  (x : ℕ) + n * (y : ℕ) + n ^ 2 * (z : ℕ)

theorem pack_nested (n : ℕ) (x y z : Fin n) :
    pack n x y z = (x : ℕ) + n * ((y : ℕ) + n * (z : ℕ)) := by
  unfold pack
  ring

theorem digit_add_mul_lt {n d q b : ℕ} (hd : d < n) (hq : q < b) :
    d + n * q < n * b := by
  calc
    d + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * b := Nat.mul_le_mul_left n hq

theorem pack_lt (n : ℕ) (x y z : Fin n) : pack n x y z < n ^ 3 := by
  rw [pack_nested, show n ^ 3 = n * (n * n) by ring]
  exact digit_add_mul_lt x.isLt (digit_add_mul_lt y.isLt z.isLt)

theorem pack_div (n : ℕ) (x y z : Fin n) :
    pack n x y z / n = (y : ℕ) + n * (z : ℕ) := by
  rw [pack_nested, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem dig_pack1 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 1 = (x : ℕ) := by
  simp [dig, pack_nested, Nat.mod_eq_of_lt x.isLt]

theorem dig_pack2 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

theorem dig_pack3 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 3 = (z : ℕ) := by
  have h : pack n x y z / n ^ 2 = (z : ℕ) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, pack_div,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt y.isLt), Nat.div_eq_of_lt y.isLt, Nat.zero_add]
  simp [dig, h, Nat.mod_eq_of_lt z.isLt]

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem pack_unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    pack n ⟨PEqualNP.UniformTemplate.dig n t 1, dig_lt hn t 1⟩ ⟨PEqualNP.UniformTemplate.dig n t 2, dig_lt hn t 2⟩
      ⟨PEqualNP.UniformTemplate.dig n t 3, dig_lt hn t 3⟩ = t := by
  have hz : t / n ^ 2 < n :=
    (Nat.div_lt_iff_lt_mul (pow_pos hn 2)).2 (by simpa [pow_succ, Nat.mul_comm] using ht)
  simp only [pack, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    show 3 - 1 = 2 by decide, pow_zero, pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hz, pow_two, ← Nat.div_div_eq_div_mul]
  calc
    t % n + n * (t / n % n) + n * n * (t / n / n) =
        t % n + n * (t / n % n + n * (t / n / n)) := by ring
    _ = t := by rw [Nat.mod_add_div, Nat.mod_add_div]

theorem setDig_pack1 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 1 v = pack n v y z := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

theorem setDig_pack2 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 2 v = pack n x v z := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one,
    Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n, pack]
  omega

theorem setDig_pack3 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 3 v = pack n x y v := by
  rw [setDig, dig_pack3]
  simp only [show 3 - 1 = 2 by decide,
    Nat.mul_comm (z : ℕ) (n ^ 2), Nat.mul_comm (v : ℕ) (n ^ 2), pack,
    Nat.add_sub_cancel]


def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 3 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 3 m s acc r])
    exact ⟨evalRule n 3 m s acc r :: tail, h.trans (by simp)⟩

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
    evalRule n 3 m s l r = evalRule n 3 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def tmpl : List Rule :=
  [.eq 2 1, .not 1, .E 2 1, .not 3, .and 2 4, .lt 3 1, .eq 2 3, .not 7, .E 2 3, .not 9, .and 8 10, .lt 1 3, .and 5 12, .ex 1 13, .and 6 11, .and 14 15, .ex 3 16, .and 5 17, .ex 1 18, .not 19, .lt 1 2, .eq 1 2, .not 22, .E 1 2, .not 24, .and 23 25, .lt 3 2, .eq 1 3, .not 28, .E 1 3, .not 30, .and 29 31, .lt 2 3, .and 26 33, .ex 2 34, .and 27 32, .and 35 36, .ex 3 37, .and 26 38, .ex 2 39, .not 40, .and 21 41, .ex 1 42, .not 43, .and 20 44, .and 5 45, .ex 2 46, .lt 2 1, .and 20 48, .ex 2 49, .not 50, .and 41 51, .and 26 52, .ex 1 53, .and 48 54, .ex 2 55, .not 56, .and 47 57]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : tmpl = tmpl.take (i - 1) ++ r :: tmpl.drop i)
    (len : (tmpl.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 3 m tmpl s
    getRel out i = evalRule n 3 m s out r := by
  let l := run n m s (tmpl.take (i - 1)) []
  let v := evalRule n 3 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 3 m tmpl s = run n m s (tmpl.drop i) (l ++ [v]) := by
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

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel s i).testBit (pack n x y z) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section Bits
variable {n m : ℕ} {s o : List ℕ} {i j k a b : ℕ} {x y z : Fin n}

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_E (h : getRel o i = evalRule n 3 m s o (.E a b)) :
    Holds o i x y z ↔ adj m (dig n (pack n x y z) a) (dig n (pack n x y z) b) = true := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_lt (h : getRel o i = evalRule n 3 m s o (.lt a b)) :
    Holds o i x y z ↔ dig n (pack n x y z) a < dig n (pack n x y z) b := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq (h : getRel o i = evalRule n 3 m s o (.eq a b)) :
    Holds o i x y z ↔ dig n (pack n x y z) a = dig n (pack n x y z) b := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt n x y z), Bool.true_and, any_vertex,
    setDig_pack1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt n x y z), Bool.true_and, any_vertex,
    setDig_pack2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt n x y z), Bool.true_and, any_vertex,
    setDig_pack3]

end Bits

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y z : Fin n) :=
  Holds (UniformTemplate.round n 3 m tmpl s) i x y z

section Rows
variable {n m : ℕ} {s : List ℕ} {x y z : Fin n}

theorem row1 : Mark m s 1 x y z ↔ (y : ℕ) = x :=
  (bit_eq (row_eq n m s 1 (.eq 2 1) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row2 : Mark m s 2 x y z ↔ ¬ Mark m s 1 x y z :=
  bit_not (row_eq n m s 2 (.not 1) rfl rfl (by decide))
theorem row3 : Mark m s 3 x y z ↔ adj m y x = true :=
  (bit_E (row_eq n m s 3 (.E 2 1) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row4 : Mark m s 4 x y z ↔ ¬ Mark m s 3 x y z :=
  bit_not (row_eq n m s 4 (.not 3) rfl rfl (by decide))
theorem row5 : Mark m s 5 x y z ↔ Mark m s 2 x y z ∧ Mark m s 4 x y z :=
  bit_and (row_eq n m s 5 (.and 2 4) rfl rfl (by decide))
theorem row6 : Mark m s 6 x y z ↔ (z : ℕ) < x :=
  (bit_lt (row_eq n m s 6 (.lt 3 1) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack3])
theorem row7 : Mark m s 7 x y z ↔ (y : ℕ) = z :=
  (bit_eq (row_eq n m s 7 (.eq 2 3) rfl rfl (by decide))).trans (by simp only [dig_pack2, dig_pack3])
theorem row8 : Mark m s 8 x y z ↔ ¬ Mark m s 7 x y z :=
  bit_not (row_eq n m s 8 (.not 7) rfl rfl (by decide))
theorem row9 : Mark m s 9 x y z ↔ adj m y z = true :=
  (bit_E (row_eq n m s 9 (.E 2 3) rfl rfl (by decide))).trans (by simp only [dig_pack2, dig_pack3])
theorem row10 : Mark m s 10 x y z ↔ ¬ Mark m s 9 x y z :=
  bit_not (row_eq n m s 10 (.not 9) rfl rfl (by decide))
theorem row11 : Mark m s 11 x y z ↔ Mark m s 8 x y z ∧ Mark m s 10 x y z :=
  bit_and (row_eq n m s 11 (.and 8 10) rfl rfl (by decide))
theorem row12 : Mark m s 12 x y z ↔ (x : ℕ) < z :=
  (bit_lt (row_eq n m s 12 (.lt 1 3) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack3])
theorem row13 : Mark m s 13 x y z ↔ Mark m s 5 x y z ∧ Mark m s 12 x y z :=
  bit_and (row_eq n m s 13 (.and 5 12) rfl rfl (by decide))
theorem row14 : Mark m s 14 x y z ↔ ∃ v : Fin n, Mark m s 13 v y z :=
  bit_ex1 (row_eq n m s 14 (.ex 1 13) rfl rfl (by decide))
theorem row15 : Mark m s 15 x y z ↔ Mark m s 6 x y z ∧ Mark m s 11 x y z :=
  bit_and (row_eq n m s 15 (.and 6 11) rfl rfl (by decide))
theorem row16 : Mark m s 16 x y z ↔ Mark m s 14 x y z ∧ Mark m s 15 x y z :=
  bit_and (row_eq n m s 16 (.and 14 15) rfl rfl (by decide))
theorem row17 : Mark m s 17 x y z ↔ ∃ v : Fin n, Mark m s 16 x y v :=
  bit_ex3 (row_eq n m s 17 (.ex 3 16) rfl rfl (by decide))
theorem row18 : Mark m s 18 x y z ↔ Mark m s 5 x y z ∧ Mark m s 17 x y z :=
  bit_and (row_eq n m s 18 (.and 5 17) rfl rfl (by decide))
theorem row19 : Mark m s 19 x y z ↔ ∃ v : Fin n, Mark m s 18 v y z :=
  bit_ex1 (row_eq n m s 19 (.ex 1 18) rfl rfl (by decide))
theorem row20 : Mark m s 20 x y z ↔ ¬ Mark m s 19 x y z :=
  bit_not (row_eq n m s 20 (.not 19) rfl rfl (by decide))
theorem row21 : Mark m s 21 x y z ↔ (x : ℕ) < y :=
  (bit_lt (row_eq n m s 21 (.lt 1 2) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row22 : Mark m s 22 x y z ↔ (x : ℕ) = y :=
  (bit_eq (row_eq n m s 22 (.eq 1 2) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row23 : Mark m s 23 x y z ↔ ¬ Mark m s 22 x y z :=
  bit_not (row_eq n m s 23 (.not 22) rfl rfl (by decide))
theorem row24 : Mark m s 24 x y z ↔ adj m x y = true :=
  (bit_E (row_eq n m s 24 (.E 1 2) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row25 : Mark m s 25 x y z ↔ ¬ Mark m s 24 x y z :=
  bit_not (row_eq n m s 25 (.not 24) rfl rfl (by decide))
theorem row26 : Mark m s 26 x y z ↔ Mark m s 23 x y z ∧ Mark m s 25 x y z :=
  bit_and (row_eq n m s 26 (.and 23 25) rfl rfl (by decide))
theorem row27 : Mark m s 27 x y z ↔ (z : ℕ) < y :=
  (bit_lt (row_eq n m s 27 (.lt 3 2) rfl rfl (by decide))).trans (by simp only [dig_pack2, dig_pack3])
theorem row28 : Mark m s 28 x y z ↔ (x : ℕ) = z :=
  (bit_eq (row_eq n m s 28 (.eq 1 3) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack3])
theorem row29 : Mark m s 29 x y z ↔ ¬ Mark m s 28 x y z :=
  bit_not (row_eq n m s 29 (.not 28) rfl rfl (by decide))
theorem row30 : Mark m s 30 x y z ↔ adj m x z = true :=
  (bit_E (row_eq n m s 30 (.E 1 3) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack3])
theorem row31 : Mark m s 31 x y z ↔ ¬ Mark m s 30 x y z :=
  bit_not (row_eq n m s 31 (.not 30) rfl rfl (by decide))
theorem row32 : Mark m s 32 x y z ↔ Mark m s 29 x y z ∧ Mark m s 31 x y z :=
  bit_and (row_eq n m s 32 (.and 29 31) rfl rfl (by decide))
theorem row33 : Mark m s 33 x y z ↔ (y : ℕ) < z :=
  (bit_lt (row_eq n m s 33 (.lt 2 3) rfl rfl (by decide))).trans (by simp only [dig_pack2, dig_pack3])
theorem row34 : Mark m s 34 x y z ↔ Mark m s 26 x y z ∧ Mark m s 33 x y z :=
  bit_and (row_eq n m s 34 (.and 26 33) rfl rfl (by decide))
theorem row35 : Mark m s 35 x y z ↔ ∃ v : Fin n, Mark m s 34 x v z :=
  bit_ex2 (row_eq n m s 35 (.ex 2 34) rfl rfl (by decide))
theorem row36 : Mark m s 36 x y z ↔ Mark m s 27 x y z ∧ Mark m s 32 x y z :=
  bit_and (row_eq n m s 36 (.and 27 32) rfl rfl (by decide))
theorem row37 : Mark m s 37 x y z ↔ Mark m s 35 x y z ∧ Mark m s 36 x y z :=
  bit_and (row_eq n m s 37 (.and 35 36) rfl rfl (by decide))
theorem row38 : Mark m s 38 x y z ↔ ∃ v : Fin n, Mark m s 37 x y v :=
  bit_ex3 (row_eq n m s 38 (.ex 3 37) rfl rfl (by decide))
theorem row39 : Mark m s 39 x y z ↔ Mark m s 26 x y z ∧ Mark m s 38 x y z :=
  bit_and (row_eq n m s 39 (.and 26 38) rfl rfl (by decide))
theorem row40 : Mark m s 40 x y z ↔ ∃ v : Fin n, Mark m s 39 x v z :=
  bit_ex2 (row_eq n m s 40 (.ex 2 39) rfl rfl (by decide))
theorem row41 : Mark m s 41 x y z ↔ ¬ Mark m s 40 x y z :=
  bit_not (row_eq n m s 41 (.not 40) rfl rfl (by decide))
theorem row42 : Mark m s 42 x y z ↔ Mark m s 21 x y z ∧ Mark m s 41 x y z :=
  bit_and (row_eq n m s 42 (.and 21 41) rfl rfl (by decide))
theorem row43 : Mark m s 43 x y z ↔ ∃ v : Fin n, Mark m s 42 v y z :=
  bit_ex1 (row_eq n m s 43 (.ex 1 42) rfl rfl (by decide))
theorem row44 : Mark m s 44 x y z ↔ ¬ Mark m s 43 x y z :=
  bit_not (row_eq n m s 44 (.not 43) rfl rfl (by decide))
theorem row45 : Mark m s 45 x y z ↔ Mark m s 20 x y z ∧ Mark m s 44 x y z :=
  bit_and (row_eq n m s 45 (.and 20 44) rfl rfl (by decide))
theorem row46 : Mark m s 46 x y z ↔ Mark m s 5 x y z ∧ Mark m s 45 x y z :=
  bit_and (row_eq n m s 46 (.and 5 45) rfl rfl (by decide))
theorem row47 : Mark m s 47 x y z ↔ ∃ v : Fin n, Mark m s 46 x v z :=
  bit_ex2 (row_eq n m s 47 (.ex 2 46) rfl rfl (by decide))
theorem row48 : Mark m s 48 x y z ↔ (y : ℕ) < x :=
  (bit_lt (row_eq n m s 48 (.lt 2 1) rfl rfl (by decide))).trans (by simp only [dig_pack1, dig_pack2])
theorem row49 : Mark m s 49 x y z ↔ Mark m s 20 x y z ∧ Mark m s 48 x y z :=
  bit_and (row_eq n m s 49 (.and 20 48) rfl rfl (by decide))
theorem row50 : Mark m s 50 x y z ↔ ∃ v : Fin n, Mark m s 49 x v z :=
  bit_ex2 (row_eq n m s 50 (.ex 2 49) rfl rfl (by decide))
theorem row51 : Mark m s 51 x y z ↔ ¬ Mark m s 50 x y z :=
  bit_not (row_eq n m s 51 (.not 50) rfl rfl (by decide))
theorem row52 : Mark m s 52 x y z ↔ Mark m s 41 x y z ∧ Mark m s 51 x y z :=
  bit_and (row_eq n m s 52 (.and 41 51) rfl rfl (by decide))
theorem row53 : Mark m s 53 x y z ↔ Mark m s 26 x y z ∧ Mark m s 52 x y z :=
  bit_and (row_eq n m s 53 (.and 26 52) rfl rfl (by decide))
theorem row54 : Mark m s 54 x y z ↔ ∃ v : Fin n, Mark m s 53 v y z :=
  bit_ex1 (row_eq n m s 54 (.ex 1 53) rfl rfl (by decide))
theorem row55 : Mark m s 55 x y z ↔ Mark m s 48 x y z ∧ Mark m s 54 x y z :=
  bit_and (row_eq n m s 55 (.and 48 54) rfl rfl (by decide))
theorem row56 : Mark m s 56 x y z ↔ ∃ v : Fin n, Mark m s 55 x v z :=
  bit_ex2 (row_eq n m s 56 (.ex 2 55) rfl rfl (by decide))
theorem row57 : Mark m s 57 x y z ↔ ¬ Mark m s 56 x y z :=
  bit_not (row_eq n m s 57 (.not 56) rfl rfl (by decide))
theorem row58 : Mark m s 58 x y z ↔ Mark m s 47 x y z ∧ Mark m s 57 x y z :=
  bit_and (row_eq n m s 58 (.and 47 57) rfl rfl (by decide))

end Rows

theorem iter_round (n m : ℕ) : ∀ k s, ∃ s', iter n 3 m tmpl (k + 1) s = UniformTemplate.round n 3 m tmpl s' := by
  intro k
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m tmpl s)

end PEqualNP.Outside.L_lib_25069_aux

namespace PEqualNP.Outside.L_lib_25069_aux

open PEqualNP.UniformTemplate

def NN (m a v : ℕ) : Prop := ¬ a = v ∧ ¬ adj m a v = true

def Small (n m a z : ℕ) : Prop := ∃ v, v < n ∧ NN m a v ∧ v < z

def Two (n m a x : ℕ) : Prop := ∃ w, w < n ∧ Small n m a w ∧ (w < x ∧ NN m a w)

def Bad (n m a : ℕ) : Prop := ∃ u, u < n ∧ NN m a u ∧ Two n m a u

def Lead (n m a : ℕ) : Prop := ¬ Bad n m a ∧ ¬ ∃ u, u < n ∧ ¬ Bad n m u ∧ u < a

def Mm (n m x : ℕ) : Prop := ∃ a, a < n ∧ NN m a x ∧ Lead n m a

section Sem
variable {n m : ℕ} {s : List ℕ} {x y z : Fin n}

theorem s5 : Mark m s 5 x y z ↔ NN m y x := by rw [row5, row2, row1, row4, row3]; rfl
theorem s11 : Mark m s 11 x y z ↔ NN m y z := by rw [row11, row8, row7, row10, row9]; rfl
theorem s13 : Mark m s 13 x y z ↔ NN m y x ∧ (x : ℕ) < z := by rw [row13, s5, row12]
theorem s14 : Mark m s 14 x y z ↔ Small n m y z := by
  simp only [row14, s13, Small, Fin.exists_iff, exists_prop]
theorem s16 : Mark m s 16 x y z ↔ Small n m y z ∧ ((z : ℕ) < x ∧ NN m y z) := by
  rw [row16, s14, row15, row6, s11]
theorem s17 : Mark m s 17 x y z ↔ Two n m y x := by
  simp only [row17, s16, Two, Fin.exists_iff, exists_prop]
theorem s18 : Mark m s 18 x y z ↔ NN m y x ∧ Two n m y x := by rw [row18, s5, s17]
theorem s19 : Mark m s 19 x y z ↔ Bad n m y := by
  simp only [row19, s18, Bad, Fin.exists_iff, exists_prop]
theorem s20 : Mark m s 20 x y z ↔ ¬ Bad n m y := by rw [row20, s19]
theorem s26 : Mark m s 26 x y z ↔ NN m x y := by rw [row26, row23, row22, row25, row24]; rfl
theorem s32 : Mark m s 32 x y z ↔ NN m x z := by rw [row32, row29, row28, row31, row30]; rfl
theorem s34 : Mark m s 34 x y z ↔ NN m x y ∧ (y : ℕ) < z := by rw [row34, s26, row33]
theorem s35 : Mark m s 35 x y z ↔ Small n m x z := by
  simp only [row35, s34, Small, Fin.exists_iff, exists_prop]
theorem s37 : Mark m s 37 x y z ↔ Small n m x z ∧ ((z : ℕ) < y ∧ NN m x z) := by
  rw [row37, s35, row36, row27, s32]
theorem s38 : Mark m s 38 x y z ↔ Two n m x y := by
  simp only [row38, s37, Two, Fin.exists_iff, exists_prop]
theorem s39 : Mark m s 39 x y z ↔ NN m x y ∧ Two n m x y := by rw [row39, s26, s38]
theorem s40 : Mark m s 40 x y z ↔ Bad n m x := by
  simp only [row40, s39, Bad, Fin.exists_iff, exists_prop]
theorem s41 : Mark m s 41 x y z ↔ ¬ Bad n m x := by rw [row41, s40]
theorem s44 : Mark m s 44 x y z ↔ ¬ ∃ u, u < n ∧ u < y ∧ ¬ Bad n m u := by
  simp only [row44, row43, row42, row21, s41, Fin.exists_iff, exists_prop]
theorem s45 : Mark m s 45 x y z ↔ Lead n m y := by
  rw [row45, s20, s44, Lead]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> rintro ⟨u, hu, a, b⟩ <;>
    exact h2 ⟨u, hu, b, a⟩
theorem s47 : Mark m s 47 x y z ↔ Mm n m x := by
  simp only [row47, row46, s5, s45, Mm, Fin.exists_iff, exists_prop]
theorem s51 : Mark m s 51 x y z ↔ ¬ ∃ u, u < n ∧ ¬ Bad n m u ∧ u < x := by
  simp only [row51, row50, row49, row48, s20, Fin.exists_iff, exists_prop]
theorem s52 : Mark m s 52 x y z ↔ Lead n m x := by rw [row52, s41, s51, Lead]
theorem s54 : Mark m s 54 x y z ↔ Mm n m y := by
  simp only [row54, row53, s26, s52, Mm, Fin.exists_iff, exists_prop]
theorem s58 : Mark m s 58 x y z ↔ Mm n m x ∧ ¬ ∃ u, u < n ∧ u < x ∧ Mm n m u := by
  simp only [row58, s47, row57, row56, row55, row48, s54, Fin.exists_iff, exists_prop]

end Sem

def QQ (n m x : ℕ) : Prop := ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
  adj m x a = false → adj m x b = false → adj m x c = false → False

def MM (n m x : ℕ) : Prop :=
  ∃ a : ℕ, a < n ∧ QQ n m a ∧ (∀ u : ℕ, u < a → ¬ QQ n m u) ∧ x ≠ a ∧ adj m a x = false

theorem qq_iff (n m a : ℕ) : QQ n m a ↔ ¬ Bad n m a := by
  constructor
  · rintro hq ⟨u, hu, ⟨h1, h2⟩, w, hw, ⟨v, hv, ⟨h3, h4⟩, hvw⟩, hwu, ⟨h5, h6⟩⟩
    exact hq u w v hvw hwu hu (fun h => h1 h.symm) (fun h => h5 h.symm) (fun h => h3 h.symm)
      (by simpa using h2) (by simpa using h6) (by simpa using h4)
  · intro hb a b c hcb hba han hax hbx hcx h1 h2 h3
    exact hb ⟨a, han, ⟨fun h => hax h.symm, by simp [h1]⟩, b, by omega,
      ⟨c, by omega, ⟨fun h => hcx h.symm, by simp [h3]⟩, hcb⟩, hba,
      ⟨fun h => hbx h.symm, by simp [h2]⟩⟩

theorem mm_iff (n m x : ℕ) : Mm n m x ↔ MM n m x := by
  unfold Mm MM Lead NN
  constructor
  · rintro ⟨a, ha, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨a, ha, (qq_iff n m a).2 h3, fun u hu hq => h4 ⟨u, by omega, (qq_iff n m u).1 hq, hu⟩,
      fun h => h1 h.symm, by simpa using h2⟩
  · rintro ⟨a, ha, h1, h2, h3, h4⟩
    refine ⟨a, ha, ⟨fun h => h3 h.symm, by simp [h4]⟩, (qq_iff n m a).1 h1, ?_⟩
    rintro ⟨u, -, hu, hua⟩
    exact h2 u hua ((qq_iff n m u).2 hu)

theorem final {n m : ℕ} (s : List ℕ) (x y z : Fin n) :
    Mark m s 58 x y z ↔ MM n m x ∧ ∀ u : ℕ, u < x → ¬ MM n m u := by
  rw [s58, mm_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu hm => h2 ⟨u, by omega, hu, (mm_iff n m u).2 hm⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨u, _, hu, hm⟩ => h2 u hu ((mm_iff n m u).1 hm)⟩

end PEqualNP.Outside.L_lib_25069_aux

open PEqualNP.Outside.L_lib_25069_aux in
theorem PEqualNP.Outside.L_lib_25069 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.and 5 12, PEqualNP.UniformTemplate.Rule.ex 1 13, PEqualNP.UniformTemplate.Rule.and 6 11, PEqualNP.UniformTemplate.Rule.and 14 15, PEqualNP.UniformTemplate.Rule.ex 3 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 23 25, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 26 33, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.ex 3 37, PEqualNP.UniformTemplate.Rule.and 26 38, PEqualNP.UniformTemplate.Rule.ex 2 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 21 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.not 43, PEqualNP.UniformTemplate.Rule.and 20 44, PEqualNP.UniformTemplate.Rule.and 5 45, PEqualNP.UniformTemplate.Rule.ex 2 46, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 20 48, PEqualNP.UniformTemplate.Rule.ex 2 49, PEqualNP.UniformTemplate.Rule.not 50, PEqualNP.UniformTemplate.Rule.and 41 51, PEqualNP.UniformTemplate.Rule.and 26 52, PEqualNP.UniformTemplate.Rule.ex 1 53, PEqualNP.UniformTemplate.Rule.and 48 54, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.not 56, PEqualNP.UniformTemplate.Rule.and 47 57]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let Q : ℕ → Prop := fun x => ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
      PEqualNP.UniformTemplate.adj m x a = false → PEqualNP.UniformTemplate.adj m x b = false → PEqualNP.UniformTemplate.adj m x c = false → False
    let M : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ Q a ∧ (∀ u : ℕ, u < a → ¬ Q u) ∧ x ≠ a ∧ PEqualNP.UniformTemplate.adj m a x = false
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 58) t = true ↔
        M (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ M u)
  ) := by
  intro n m k hn hk T s Q M t ht
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s', hs⟩ := iter_round n m k' (tmpl.map fun _ => 0)
  have hn' : 0 < n := hn
  have key := final (m := m) s' ⟨PEqualNP.UniformTemplate.dig n t 1, dig_lt hn' t 1⟩ ⟨PEqualNP.UniformTemplate.dig n t 2, dig_lt hn' t 2⟩
    ⟨PEqualNP.UniformTemplate.dig n t 3, dig_lt hn' t 3⟩
  unfold Mark Holds at key
  rw [pack_unpack hn' ht] at key
  change (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m tmpl (k' + 1) (tmpl.map fun _ => 0)) 58).testBit t = true ↔ _
  rw [hs]
  exact key
