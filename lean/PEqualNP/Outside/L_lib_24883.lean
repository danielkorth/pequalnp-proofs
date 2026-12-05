import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24883_aux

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

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem dig_add_high {n : ℕ} (hn : 0 < n) (r c b : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    dig n (r + c * n ^ 4) b = dig n r b := by
  have e1 : c * n ^ 4 = (c * n ^ (4 - b) * n) * n ^ (b - 1) := by
    interval_cases b <;> norm_num <;> ring
  unfold dig
  rw [e1, Nat.add_mul_div_right _ _ (pow_pos hn _), Nat.add_mul_mod_self_right]

theorem split5 {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 5) :
    t = t % n ^ 4 + dig n t 5 * n ^ 4 ∧ t % n ^ 4 < n ^ 4 ∧ dig n t 5 = t / n ^ 4 := by
  have hq : t / n ^ 4 < n :=
    (Nat.div_lt_iff_lt_mul (pow_pos hn 4)).2 (by rw [← pow_succ']; exact ht)
  have hd : dig n t 5 = t / n ^ 4 := by
    unfold dig
    exact Nat.mod_eq_of_lt hq
  refine ⟨?_, Nat.mod_lt _ (pow_pos hn 4), hd⟩
  rw [hd, Nat.mul_comm]
  exact (Nat.mod_add_div t (n ^ 4)).symm

theorem setDig5_eq {n t v : ℕ} (hn : 0 < n) (ht : t < n ^ 5) :
    setDig n t 5 v = t % n ^ 4 + v * n ^ 4 := by
  obtain ⟨h1, -, -⟩ := split5 hn ht
  unfold setDig
  simp only [show 5 - 1 = 4 from rfl]
  generalize t % n ^ 4 = r at h1 ⊢
  generalize dig n t 5 * n ^ 4 = q at h1 ⊢
  omega

theorem setDig5_lt {n t v : ℕ} (hn : 0 < n) (ht : t < n ^ 5) (hv : v < n) :
    setDig n t 5 v < n ^ 5 := by
  rw [setDig5_eq hn ht]
  have hr := Nat.mod_lt t (pow_pos hn 4)
  calc t % n ^ 4 + v * n ^ 4 < (v + 1) * n ^ 4 := by rw [Nat.succ_mul]; omega
    _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hv
    _ = n ^ 5 := by ring

theorem dig_setDig5_same {n t v : ℕ} (hn : 0 < n) (ht : t < n ^ 5) (hv : v < n) :
    dig n (setDig n t 5 v) 5 = v := by
  rw [setDig5_eq hn ht]
  unfold dig
  simp only [show 5 - 1 = 4 from rfl]
  rw [Nat.add_mul_div_right _ _ (pow_pos hn 4), Nat.div_eq_of_lt (Nat.mod_lt t (pow_pos hn 4)),
    Nat.zero_add, Nat.mod_eq_of_lt hv]

theorem dig_setDig5_other {n t v b : ℕ} (hn : 0 < n) (ht : t < n ^ 5)
    (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    dig n (setDig n t 5 v) b = dig n t b := by
  obtain ⟨h1, -, -⟩ := split5 hn ht
  rw [setDig5_eq hn ht, dig_add_high hn _ _ _ hb1 hb4]
  conv_rhs => rw [h1]
  rw [dig_add_high hn _ _ _ hb1 hb4]

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 5 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 5 m s acc r])
    exact ⟨evalRule n 5 m s acc r :: tail, h.trans (by simp)⟩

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
    evalRule n 5 m s l r = evalRule n 5 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def tmpl : List Rule :=
  [.lt 5 1, .lt 3 5, .and 1 2, .lt 3 1, .ex 5 3, .not 5, .and 4 6, .lt 5 2, .ex 5 8, .not 9,
   .lt 4 5, .ex 5 11, .not 12, .and 7 10, .and 14 13, .eq 1 3, .lt 5 2, .lt 4 5, .and 17 18,
   .lt 4 2, .ex 5 19, .not 21, .and 20 22, .and 16 23, .or 15 24]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : tmpl = tmpl.take (i - 1) ++ r :: tmpl.drop i)
    (len : (tmpl.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 5 m tmpl s
    getRel out i = evalRule n 5 m s out r := by
  let l := run n m s (tmpl.take (i - 1)) []
  let v := evalRule n 5 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 5 m tmpl s = run n m s (tmpl.drop i) (l ++ [v]) := by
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

def Holds (s : List ℕ) (i t : ℕ) : Prop :=
  (getRel s i).testBit t = true

section Bits
variable {n m : ℕ} {s o : List ℕ} {i j k a b t : ℕ}

theorem bit_and (h : getRel o i = evalRule n 5 m s o (.and j k)) :
    Holds o i t ↔ Holds o j t ∧ Holds o k t := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 5 m s o (.or j k)) :
    Holds o i t ↔ Holds o j t ∨ Holds o k t := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 5 m s o (.not j)) (ht : t < n ^ 5) :
    Holds o i t ↔ ¬ Holds o j t := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht]

theorem bit_lt (h : getRel o i = evalRule n 5 m s o (.lt a b)) (ht : t < n ^ 5) :
    Holds o i t ↔ dig n t a < dig n t b := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, ht]

theorem bit_eq (h : getRel o i = evalRule n 5 m s o (.eq a b)) (ht : t < n ^ 5) :
    Holds o i t ↔ dig n t a = dig n t b := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, ht]

theorem bit_ex (h : getRel o i = evalRule n 5 m s o (.ex a j)) (ht : t < n ^ 5) :
    Holds o i t ↔ ∃ v, v < n ∧ Holds o j (setDig n t a v) := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, ht, List.any_eq_true]

end Bits

abbrev Mark (n m : ℕ) (s : List ℕ) (i t : ℕ) :=
  Holds (UniformTemplate.round n 5 m tmpl s) i t

section Rows
variable {n m : ℕ} {s : List ℕ} {t : ℕ}

theorem row1 (ht : t < n ^ 5) : Mark n m s 1 t ↔ dig n t 5 < dig n t 1 :=
  bit_lt (row_eq n m s 1 _ rfl rfl (by decide)) ht
theorem row2 (ht : t < n ^ 5) : Mark n m s 2 t ↔ dig n t 3 < dig n t 5 :=
  bit_lt (row_eq n m s 2 _ rfl rfl (by decide)) ht
theorem row3 : Mark n m s 3 t ↔ Mark n m s 1 t ∧ Mark n m s 2 t :=
  bit_and (row_eq n m s 3 _ rfl rfl (by decide))
theorem row4 (ht : t < n ^ 5) : Mark n m s 4 t ↔ dig n t 3 < dig n t 1 :=
  bit_lt (row_eq n m s 4 _ rfl rfl (by decide)) ht
theorem row5 (ht : t < n ^ 5) : Mark n m s 5 t ↔ ∃ v, v < n ∧ Mark n m s 3 (setDig n t 5 v) :=
  bit_ex (row_eq n m s 5 _ rfl rfl (by decide)) ht
theorem row6 (ht : t < n ^ 5) : Mark n m s 6 t ↔ ¬ Mark n m s 5 t :=
  bit_not (row_eq n m s 6 _ rfl rfl (by decide)) ht
theorem row7 : Mark n m s 7 t ↔ Mark n m s 4 t ∧ Mark n m s 6 t :=
  bit_and (row_eq n m s 7 _ rfl rfl (by decide))
theorem row8 (ht : t < n ^ 5) : Mark n m s 8 t ↔ dig n t 5 < dig n t 2 :=
  bit_lt (row_eq n m s 8 _ rfl rfl (by decide)) ht
theorem row9 (ht : t < n ^ 5) : Mark n m s 9 t ↔ ∃ v, v < n ∧ Mark n m s 8 (setDig n t 5 v) :=
  bit_ex (row_eq n m s 9 _ rfl rfl (by decide)) ht
theorem row10 (ht : t < n ^ 5) : Mark n m s 10 t ↔ ¬ Mark n m s 9 t :=
  bit_not (row_eq n m s 10 _ rfl rfl (by decide)) ht
theorem row11 (ht : t < n ^ 5) : Mark n m s 11 t ↔ dig n t 4 < dig n t 5 :=
  bit_lt (row_eq n m s 11 _ rfl rfl (by decide)) ht
theorem row12 (ht : t < n ^ 5) : Mark n m s 12 t ↔ ∃ v, v < n ∧ Mark n m s 11 (setDig n t 5 v) :=
  bit_ex (row_eq n m s 12 _ rfl rfl (by decide)) ht
theorem row13 (ht : t < n ^ 5) : Mark n m s 13 t ↔ ¬ Mark n m s 12 t :=
  bit_not (row_eq n m s 13 _ rfl rfl (by decide)) ht
theorem row14 : Mark n m s 14 t ↔ Mark n m s 7 t ∧ Mark n m s 10 t :=
  bit_and (row_eq n m s 14 _ rfl rfl (by decide))
theorem row15 : Mark n m s 15 t ↔ Mark n m s 14 t ∧ Mark n m s 13 t :=
  bit_and (row_eq n m s 15 _ rfl rfl (by decide))
theorem row16 (ht : t < n ^ 5) : Mark n m s 16 t ↔ dig n t 1 = dig n t 3 :=
  bit_eq (row_eq n m s 16 _ rfl rfl (by decide)) ht
theorem row17 (ht : t < n ^ 5) : Mark n m s 17 t ↔ dig n t 5 < dig n t 2 :=
  bit_lt (row_eq n m s 17 _ rfl rfl (by decide)) ht
theorem row18 (ht : t < n ^ 5) : Mark n m s 18 t ↔ dig n t 4 < dig n t 5 :=
  bit_lt (row_eq n m s 18 _ rfl rfl (by decide)) ht
theorem row19 : Mark n m s 19 t ↔ Mark n m s 17 t ∧ Mark n m s 18 t :=
  bit_and (row_eq n m s 19 _ rfl rfl (by decide))
theorem row20 (ht : t < n ^ 5) : Mark n m s 20 t ↔ dig n t 4 < dig n t 2 :=
  bit_lt (row_eq n m s 20 _ rfl rfl (by decide)) ht
theorem row21 (ht : t < n ^ 5) : Mark n m s 21 t ↔ ∃ v, v < n ∧ Mark n m s 19 (setDig n t 5 v) :=
  bit_ex (row_eq n m s 21 _ rfl rfl (by decide)) ht
theorem row22 (ht : t < n ^ 5) : Mark n m s 22 t ↔ ¬ Mark n m s 21 t :=
  bit_not (row_eq n m s 22 _ rfl rfl (by decide)) ht
theorem row23 : Mark n m s 23 t ↔ Mark n m s 20 t ∧ Mark n m s 22 t :=
  bit_and (row_eq n m s 23 _ rfl rfl (by decide))
theorem row24 : Mark n m s 24 t ↔ Mark n m s 16 t ∧ Mark n m s 23 t :=
  bit_and (row_eq n m s 24 _ rfl rfl (by decide))
theorem row25 : Mark n m s 25 t ↔ Mark n m s 15 t ∨ Mark n m s 24 t :=
  bit_or (row_eq n m s 25 _ rfl rfl (by decide))

end Rows

section Sem
variable {n m : ℕ} {s : List ℕ} {t : ℕ}

theorem sem5 (hn : 0 < n) (ht : t < n ^ 5) :
    Mark n m s 5 t ↔ ∃ v, v < n ∧ v < dig n t 1 ∧ dig n t 3 < v := by
  rw [row5 ht]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hl := setDig5_lt hn ht hv
  rw [row3, row1 hl, row2 hl, dig_setDig5_same hn ht hv,
    dig_setDig5_other hn ht (by norm_num) (by norm_num),
    dig_setDig5_other hn ht (by norm_num) (by norm_num)]

theorem sem9 (hn : 0 < n) (ht : t < n ^ 5) :
    Mark n m s 9 t ↔ ∃ v, v < n ∧ v < dig n t 2 := by
  rw [row9 ht]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hl := setDig5_lt hn ht hv
  rw [row8 hl, dig_setDig5_same hn ht hv,
    dig_setDig5_other hn ht (by norm_num) (by norm_num)]

theorem sem12 (hn : 0 < n) (ht : t < n ^ 5) :
    Mark n m s 12 t ↔ ∃ v, v < n ∧ dig n t 4 < v := by
  rw [row12 ht]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hl := setDig5_lt hn ht hv
  rw [row11 hl, dig_setDig5_same hn ht hv,
    dig_setDig5_other hn ht (by norm_num) (by norm_num)]

theorem sem21 (hn : 0 < n) (ht : t < n ^ 5) :
    Mark n m s 21 t ↔ ∃ v, v < n ∧ v < dig n t 2 ∧ dig n t 4 < v := by
  rw [row21 ht]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hl := setDig5_lt hn ht hv
  rw [row19, row17 hl, row18 hl, dig_setDig5_same hn ht hv,
    dig_setDig5_other hn ht (by norm_num) (by norm_num),
    dig_setDig5_other hn ht (by norm_num) (by norm_num)]

theorem sem25 (hn : 0 < n) (ht : t < n ^ 5) :
    Mark n m s 25 t ↔
      (dig n t 1 = dig n t 3 + 1 ∧ dig n t 2 = 0 ∧ dig n t 4 + 1 = n) ∨
      (dig n t 1 = dig n t 3 ∧ dig n t 2 = dig n t 4 + 1) := by
  have h1 := dig_lt hn t 1
  have h2 := dig_lt hn t 2
  have h3 := dig_lt hn t 3
  have h4 := dig_lt hn t 4
  rw [row25, row15, row14, row13 ht, sem12 hn ht, row7, row4 ht, row6 ht, sem5 hn ht,
    row10 ht, sem9 hn ht, row24, row16 ht, row23, row20 ht, row22 ht, sem21 hn ht]
  apply or_congr
  · constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hne
        exact hb ⟨dig n t 3 + 1, by omega, by omega, by omega⟩
      · by_contra hne
        exact hc ⟨0, by omega, by omega⟩
      · by_contra hne
        exact hd ⟨dig n t 4 + 1, by omega, by omega⟩
    · rintro ⟨ha, hb, hc⟩
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨v, -, hv1, hv2⟩; omega
      · rintro ⟨v, -, hv1⟩; omega
      · rintro ⟨v, hv, hv1⟩; omega
  · constructor
    · rintro ⟨ha, hb, hc⟩
      refine ⟨ha, ?_⟩
      by_contra hne
      exact hc ⟨dig n t 4 + 1, by omega, by omega, by omega⟩
    · rintro ⟨ha, hb⟩
      refine ⟨ha, by omega, ?_⟩
      rintro ⟨v, -, hv1, hv2⟩; omega

end Sem

theorem lex {n a b c d : ℕ} (hb : b < n) (hd : d < n) (h : a * n + b = c * n + d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | hac | hac
  · exfalso
    have : (a + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hac
    rw [Nat.succ_mul] at this
    omega
  · subst hac; omega
  · exfalso
    have : (c + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hac
    rw [Nat.succ_mul] at this
    omega

theorem arith {n x1 x2 x3 x4 : ℕ} (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) (h4 : x4 < n) :
    ((n - 1 - x3) * n + (n - 1 - x4) = (n - 1 - x1) * n + (n - 1 - x2) + 1) ↔
      ((x1 = x3 + 1 ∧ x2 = 0 ∧ x4 + 1 = n) ∨ (x1 = x3 ∧ x2 = x4 + 1)) := by
  constructor
  · intro h
    by_cases hc : x2 = 0
    · have h' : (n - 1 - x3) * n + (n - 1 - x4) = (n - 1 - x1 + 1) * n + 0 := by
        rw [Nat.succ_mul]; omega
      obtain ⟨ha, hb⟩ := lex (by omega) (by omega) h'
      left; omega
    · have h' : (n - 1 - x3) * n + (n - 1 - x4) = (n - 1 - x1) * n + (n - 1 - x2 + 1) := by
        omega
      obtain ⟨ha, hb⟩ := lex (by omega) (by omega) h'
      right; omega
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb⟩)
    · have e : n - 1 - x3 = (n - 1 - x1) + 1 := by omega
      rw [e, Nat.succ_mul]
      omega
    · subst ha
      omega

theorem iter_round (n m : ℕ) : ∀ k s, ∃ s', iter n 5 m tmpl (k + 1) s = UniformTemplate.round n 5 m tmpl s' := by
  intro k
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (UniformTemplate.round n 5 m tmpl s)

end PEqualNP.Outside.L_lib_24883_aux

open PEqualNP.Outside.L_lib_24883_aux in
theorem PEqualNP.Outside.L_lib_24883 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 5 1, PEqualNP.UniformTemplate.Rule.lt 3 5, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.ex 5 3, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 4 6, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.ex 5 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.ex 5 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 7 10, PEqualNP.UniformTemplate.Rule.and 14 13, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.and 17 18, PEqualNP.UniformTemplate.Rule.lt 4 2, PEqualNP.UniformTemplate.Rule.ex 5 19, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 20 22, PEqualNP.UniformTemplate.Rule.and 16 23, PEqualNP.UniformTemplate.Rule.or 15 24]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 5 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 5 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔ (n - 1 - PEqualNP.UniformTemplate.dig n t 3) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 4) = (n - 1 - PEqualNP.UniformTemplate.dig n t 1) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 2) + 1)
  ) := by
  intro n m k hn hk T s t ht
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s', hs⟩ := iter_round n m k' (tmpl.map fun _ => 0)
  have hn' : 0 < n := hn
  have key := sem25 (m := m) (s := s') hn' ht
  unfold Mark Holds at key
  change (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 5 m tmpl (k' + 1) (tmpl.map fun _ => 0)) 25).testBit t = true ↔ _
  rw [hs, key]
  exact (arith (dig_lt hn' t 1) (dig_lt hn' t 2) (dig_lt hn' t 3) (dig_lt hn' t 4)).symm
