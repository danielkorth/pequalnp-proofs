import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24600_aux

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

theorem dig_mod {n t a r : ℕ} (ha : 1 ≤ a) (har : a ≤ r) :
    dig n (t % n ^ r) a = dig n t a := by
  unfold dig
  obtain ⟨j, rfl⟩ : ∃ j, r = (a - 1) + (j + 1) := ⟨r - a, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self n (Nat.succ_ne_zero j))]

theorem dig_mul_le (n s a : ℕ) : dig n s a * n ^ (a - 1) ≤ s := by
  unfold dig
  calc s / n ^ (a - 1) % n * n ^ (a - 1) ≤ s / n ^ (a - 1) * n ^ (a - 1) :=
        Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    _ ≤ s := Nat.div_mul_le_self s _

theorem setDig_lt {n s a v r : ℕ} (ha : 1 ≤ a) (har : a ≤ r) (hs : s < n ^ r)
    (hv : v < n) : setDig n s a v < n ^ r := by
  have hn : 0 < n := by omega
  unfold setDig dig
  set p := n ^ (a - 1) with hp
  have hp0 : 0 < p := by positivity
  have hN : n ^ r = p * n * n ^ (r - a) := by
    rw [hp, ← pow_succ, ← pow_add]; congr 1; omega
  have hdec : s = s % p + p * (s / p % n) + p * n * (s / (p * n)) := by
    have h1 := Nat.mod_add_div s (p * n)
    rw [Nat.mod_mul] at h1
    linarith
  have hh : s / (p * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [hN] at hs
    linarith [mul_comm (n ^ (r - a)) (p * n)]
  have hlo : s % p < p := Nat.mod_lt _ hp0
  rw [hN]
  generalize s % p = lo at *
  generalize s / p % n = d at *
  generalize s / (p * n) = h at *
  have e : s - d * p + v * p = lo + v * p + p * n * h := by
    rw [hdec]; rw [mul_comm d p]; omega
  rw [e]
  have h1 : lo + v * p < p * n := by nlinarith
  have h2 : h + 1 ≤ n ^ (r - a) := hh
  nlinarith

theorem setDig_mod {n t a v r : ℕ} (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    setDig n t a v % n ^ r = setDig n (t % n ^ r) a v := by
  have hn : 0 < n := by omega
  have hN : 0 < n ^ r := by positivity
  have hd := dig_mod (n := n) (t := t) ha har
  have h1 := dig_mul_le n (t % n ^ r) a
  have hlt := setDig_lt ha har (Nat.mod_lt t hN) hv
  unfold setDig at hlt ⊢
  rw [hd] at h1 hlt ⊢
  have h2 := Nat.mod_add_div t (n ^ r)
  generalize dig n t a * n ^ (a - 1) = D at *
  generalize v * n ^ (a - 1) = V at *
  generalize t % n ^ r = m at *
  have e : t - D + V = (m - D + V) + n ^ r * (t / n ^ r) := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

def Cyl (N N' x' x : ℕ) : Prop :=
  (∀ t, x'.testBit t = (decide (t < N') && x.testBit (t % N))) ∧
    ∀ t, N ≤ t → x.testBit t = false

theorem cyl_zero (N N' : ℕ) : Cyl N N' 0 0 := by
  constructor <;> intros <;> simp

theorem cyl_and {N N' x' x y' y : ℕ} (hx : Cyl N N' x' x) (hy : Cyl N N' y' y) :
    Cyl N N' (x' &&& y') (x &&& y) := by
  constructor
  · intro t; simp only [Nat.testBit_and, hx.1, hy.1]; cases decide (t < N') <;> simp
  · intro t ht; simp [Nat.testBit_and, hx.2 t ht]

theorem cyl_or {N N' x' x y' y : ℕ} (hx : Cyl N N' x' x) (hy : Cyl N N' y' y) :
    Cyl N N' (x' ||| y') (x ||| y) := by
  constructor
  · intro t; simp only [Nat.testBit_or, hx.1, hy.1]; cases decide (t < N') <;> simp
  · intro t ht; simp [Nat.testBit_or, hx.2 t ht, hy.2 t ht]

theorem cyl_not {N N' y' y : ℕ} (hN : 0 < N) (hy : Cyl N N' y' y) :
    Cyl N N' ((2 ^ N' - 1) ^^^ y') ((2 ^ N - 1) ^^^ y) := by
  constructor
  · intro t
    simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hy.1,
      decide_eq_true (Nat.mod_lt t hN)]
    cases decide (t < N') <;> simp
  · intro t ht
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hy.2 t ht]
    omega

theorem cyl_maskOf {N N' : ℕ} (p' p : ℕ → Bool) (h : ∀ t, t < N' → p' t = p (t % N))
    (hN : 0 < N) : Cyl N N' (maskOf N' p') (maskOf N p) := by
  constructor
  · intro t
    rw [testBit_maskOf, testBit_maskOf]
    by_cases ht : t < N'
    · simp [ht, h t ht, Nat.mod_lt t hN]
    · simp [ht]
  · intro t ht
    rw [testBit_maskOf]; simp; omega

theorem getD_rel {R : ℕ → ℕ → Prop} (h0 : R 0 0) {l' l : List ℕ} (h : List.Forall₂ R l' l) :
    ∀ j, R (l'.getD j 0) (l.getD j 0) := by
  induction h with
  | nil => intro j; simpa using h0
  | cons hab _ ih =>
    intro j
    cases j with
    | zero => simpa using hab
    | succ j => simpa using ih j

def Ok (r : ℕ) : Rule → Prop
  | .E a b | .eq a b | .lt a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

theorem ok_of_wfAux (r d : ℕ) (o : Bool) :
    ∀ (rules : List Rule) (j : ℕ), wfAux r d o j rules = true → ∀ rl ∈ rules, Ok r rl := by
  intro rules
  induction rules with
  | nil => simp
  | cons hd tl ih =>
    intro j h rl hrl
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with rfl | hm
    · have h1 := h.1
      cases rl <;> simp_all [Ok]
    · exact ih (j + 1) h.2 rl hm

theorem cyl_getRel {N N' : ℕ} {l' l : List ℕ} (h : List.Forall₂ (Cyl N N') l' l) (i : ℕ) :
    Cyl N N' (getRel l' i) (getRel l i) :=
  getD_rel (cyl_zero N N') h (i - 1)

theorem cyl_eval {n r r' m : ℕ} (hn : 1 ≤ n) (hrr : r ≤ r') {prv' prv cur' cur : List ℕ}
    (hp : List.Forall₂ (Cyl (n ^ r) (n ^ r')) prv' prv)
    (hc : List.Forall₂ (Cyl (n ^ r) (n ^ r')) cur' cur) (rl : Rule) (hok : Ok r rl) :
    Cyl (n ^ r) (n ^ r') (evalRule n r' m prv' cur' rl) (evalRule n r m prv cur rl) := by
  have hN : 0 < n ^ r := by positivity
  cases rl with
  | E a b =>
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hok
    exact cyl_maskOf _ _ (fun t _ => by simp only [dig_mod ha1 ha2, dig_mod hb1 hb2]) hN
  | eq a b =>
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hok
    exact cyl_maskOf _ _ (fun t _ => by simp only [dig_mod ha1 ha2, dig_mod hb1 hb2]) hN
  | lt a b =>
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hok
    exact cyl_maskOf _ _ (fun t _ => by simp only [dig_mod ha1 ha2, dig_mod hb1 hb2]) hN
  | and i k => exact cyl_and (cyl_getRel hc i) (cyl_getRel hc k)
  | or i k => exact cyl_or (cyl_getRel hc i) (cyl_getRel hc k)
  | not i => exact cyl_not hN (cyl_getRel hc i)
  | prev i => exact cyl_getRel hp i
  | ex a i =>
    obtain ⟨ha1, ha2⟩ := hok
    have hw := cyl_getRel hc i
    refine cyl_maskOf _ _ (fun t ht => ?_) hN
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    have key : ∀ v, v < n → (getRel cur' i).testBit (setDig n t a v) =
        (getRel cur i).testBit (setDig n (t % n ^ r) a v) := by
      intro v hv
      rw [hw.1, setDig_mod ha1 ha2 hv,
        decide_eq_true (setDig_lt ha1 (ha2.trans hrr) ht hv), Bool.true_and]
    constructor
    · rintro ⟨v, hv, hb⟩; exact ⟨v, hv, (key v hv) ▸ hb⟩
    · rintro ⟨v, hv, hb⟩; exact ⟨v, hv, (key v hv).symm ▸ hb⟩

theorem cyl_round {n r r' m : ℕ} (hn : 1 ≤ n) (hrr : r ≤ r') (rules : List Rule)
    (hok : ∀ rl ∈ rules, Ok r rl) {prv' prv : List ℕ}
    (hp : List.Forall₂ (Cyl (n ^ r) (n ^ r')) prv' prv) :
    List.Forall₂ (Cyl (n ^ r) (n ^ r'))
      (UniformTemplate.round n r' m rules prv') (UniformTemplate.round n r m rules prv) := by
  unfold UniformTemplate.round
  suffices ∀ cur' cur, List.Forall₂ (Cyl (n ^ r) (n ^ r')) cur' cur →
      List.Forall₂ (Cyl (n ^ r) (n ^ r'))
        (rules.foldl (fun cur rl => cur ++ [evalRule n r' m prv' cur rl]) cur')
        (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur) from
    this [] [] List.Forall₂.nil
  induction rules with
  | nil => intro cur' cur h; exact h
  | cons rl rs ih =>
    intro cur' cur h
    simp only [List.foldl_cons]
    apply ih (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    exact List.rel_append h (List.Forall₂.cons
      (cyl_eval hn hrr hp h rl (hok rl List.mem_cons_self)) List.Forall₂.nil)

theorem cyl_iter {n r r' m : ℕ} (hn : 1 ≤ n) (hrr : r ≤ r') (rules : List Rule)
    (hok : ∀ rl ∈ rules, Ok r rl) (k : ℕ) : ∀ {s' s : List ℕ},
    List.Forall₂ (Cyl (n ^ r) (n ^ r')) s' s →
    List.Forall₂ (Cyl (n ^ r) (n ^ r')) (iter n r' m rules k s') (iter n r m rules k s) := by
  induction k with
  | zero => intro s' s h; exact h
  | succ k ih => intro s' s h; exact ih (cyl_round hn hrr rules hok h)

theorem cyl_full {N N' x' x : ℕ} (hN : 0 < N) (hNN : N ≤ N') (h : Cyl N N' x' x) :
    (x' == 2 ^ N' - 1) = (x == 2 ^ N - 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · have := h.1 t
      rw [hx, Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt ht] at this
      simp [ht, show t < N' by omega] at this ⊢
      exact this
    · rw [h.2 t (by omega)]; simp [ht]
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro t
    rw [h.1 t, hx, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true (Nat.mod_lt t hN), Bool.and_true]

theorem init_rel (N N' : ℕ) (rules : List Rule) :
    List.Forall₂ (Cyl N N') (rules.map fun _ => 0) (rules.map fun _ => 0) := by
  induction rules with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons (cyl_zero N N') ih

end PEqualNP.Outside.L_lib_24600_aux

open PEqualNP.Outside.L_lib_24600_aux in
theorem PEqualNP.Outside.L_lib_24600 : (
  ∀ (n r r' m : ℕ) (o : Bool) (rules : List PEqualNP.UniformTemplate.Rule),
    1 ≤ n → r ≤ r' → PEqualNP.UniformTemplate.WellFormed r o rules = true →
    (∀ k : ℕ, rules.length * n ^ r ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m rules) →
    PEqualNP.UniformTemplate.answer n r' m rules = PEqualNP.UniformTemplate.answer n r m rules ∧
    (∀ k : ℕ, rules.length * n ^ r' ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r' m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r') - 1) = PEqualNP.UniformTemplate.answer n r' m rules)
  ) := by
  intro n r r' m o rules hn hrr hwf hfix
  have hN : 0 < n ^ r := by positivity
  have hNN : n ^ r ≤ n ^ r' := Nat.pow_le_pow_right hn hrr
  have hok : ∀ rl ∈ rules, Ok r rl := by
    simp only [UniformTemplate.WellFormed, Bool.and_eq_true] at hwf
    exact ok_of_wfAux r rules.length o rules 0 hwf.2
  have key : ∀ k, rules.length * n ^ r' ≤ k →
      (UniformTemplate.getRel (UniformTemplate.iter n r' m rules k (rules.map fun _ => 0))
        rules.length == 2 ^ (n ^ r') - 1) = UniformTemplate.answer n r m rules := by
    intro k hk
    rw [cyl_full hN hNN (cyl_getRel (cyl_iter hn hrr rules hok k (init_rel _ _ rules)) _)]
    exact hfix k (le_trans (Nat.mul_le_mul_left _ hNN) hk)
  have hans : UniformTemplate.answer n r' m rules = UniformTemplate.answer n r m rules :=
    key _ le_rfl
  refine ⟨hans, fun k hk => ?_⟩
  rw [hans]; exact key k hk
