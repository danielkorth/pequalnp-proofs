import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171480_aux
open PEqualNP.MetaComplexity

variable {n : ℕ}

def lv (b v : Bool) : Bool := if b then v else !v

def tm (i : Fin n) (v c : Bool) (A B : DMFormula n) : ℕ :=
  match A with
  | .lit j b => if j = i ∧ lv b v = c then B.leaves else 0
  | _ => 0

def sib (i : Fin n) (v : Bool) : DMFormula n → ℕ
  | .lit _ _ => 0
  | .and A B => sib i v A + sib i v B + tm i v false A B + tm i v false B A
  | .or A B => sib i v A + sib i v B + tm i v true A B + tm i v true B A

def cnt (i : Fin n) : DMFormula n → ℕ
  | .lit j _ => if j = i then 1 else 0
  | .and A B => cnt i A + cnt i B
  | .or A B => cnt i A + cnt i B

def lf (i : Fin n) : DMFormula n → ℕ
  | .lit j _ => if j = i then 1 else 0
  | _ => 0

def isLitI (i : Fin n) : DMFormula n → Prop
  | .lit j _ => j = i
  | _ => False

def good (i : Fin n) : DMFormula n → Prop
  | .lit _ _ => True
  | .and A B => good i A ∧ good i B ∧ (isLitI i A → cnt i B = 0) ∧ (isLitI i B → cnt i A = 0)
  | .or A B => good i A ∧ good i B ∧ (isLitI i A → cnt i B = 0) ∧ (isLitI i B → cnt i A = 0)

def mkAnd : Bool ⊕ DMFormula n → Bool ⊕ DMFormula n → Bool ⊕ DMFormula n
  | .inl false, _ => .inl false
  | .inl true, r => r
  | .inr _, .inl false => .inl false
  | .inr a, .inl true => .inr a
  | .inr a, .inr b => .inr (.and a b)

def mkOr : Bool ⊕ DMFormula n → Bool ⊕ DMFormula n → Bool ⊕ DMFormula n
  | .inl true, _ => .inl true
  | .inl false, r => r
  | .inr _, .inl true => .inl true
  | .inr a, .inl false => .inr a
  | .inr a, .inr b => .inr (.or a b)

def evR (x : Fin n → Bool) : Bool ⊕ DMFormula n → Bool
  | .inl c => c
  | .inr φ => φ.eval x

def szR : Bool ⊕ DMFormula n → ℕ
  | .inl _ => 0
  | .inr φ => φ.leaves

def restr (i : Fin n) (v : Bool) : DMFormula n → Bool ⊕ DMFormula n
  | .lit j b => if j = i then .inl (lv b v) else .inr (.lit j b)
  | .and A B => mkAnd (restr i v A) (restr i v B)
  | .or A B => mkOr (restr i v A) (restr i v B)

lemma evR_mkAnd (x : Fin n → Bool) (r s : Bool ⊕ DMFormula n) :
    evR x (mkAnd r s) = (evR x r && evR x s) := by
  rcases r with (_ | _) | _ <;> rcases s with (_ | _) | _ <;> simp [mkAnd, evR, DMFormula.eval]

lemma evR_mkOr (x : Fin n → Bool) (r s : Bool ⊕ DMFormula n) :
    evR x (mkOr r s) = (evR x r || evR x s) := by
  rcases r with (_ | _) | _ <;> rcases s with (_ | _) | _ <;> simp [mkOr, evR, DMFormula.eval]

lemma szR_mkAnd (r s : Bool ⊕ DMFormula n) : szR (mkAnd r s) ≤ szR r + szR s := by
  rcases r with (_ | _) | _ <;> rcases s with (_ | _) | _ <;> simp [mkAnd, szR, DMFormula.leaves]

lemma szR_mkOr (r s : Bool ⊕ DMFormula n) : szR (mkOr r s) ≤ szR r + szR s := by
  rcases r with (_ | _) | _ <;> rcases s with (_ | _) | _ <;> simp [mkOr, szR, DMFormula.leaves]

lemma mkAnd_false_r (r : Bool ⊕ DMFormula n) : mkAnd r (.inl false) = .inl false := by
  rcases r with (_ | _) | _ <;> rfl

lemma mkAnd_true_r (r : Bool ⊕ DMFormula n) : mkAnd r (.inl true) = r := by
  rcases r with (_ | _) | _ <;> rfl

lemma mkOr_true_r (r : Bool ⊕ DMFormula n) : mkOr r (.inl true) = .inl true := by
  rcases r with (_ | _) | _ <;> rfl

lemma mkOr_false_r (r : Bool ⊕ DMFormula n) : mkOr r (.inl false) = r := by
  rcases r with (_ | _) | _ <;> rfl

lemma leaves_pos (φ : DMFormula n) : 0 < φ.leaves := by
  induction φ <;> simp [DMFormula.leaves] <;> omega

lemma evR_restr (i : Fin n) (v : Bool) (x : Fin n → Bool) (φ : DMFormula n) :
    evR x (restr i v φ) = φ.eval (Function.update x i v) := by
  induction φ with
  | lit j b =>
    by_cases h : j = i
    · subst h; cases b <;> simp [restr, evR, lv, DMFormula.eval]
    · simp [restr, h, evR, DMFormula.eval]
  | and A B ihA ihB => simp [restr, evR_mkAnd, ihA, ihB, DMFormula.eval]
  | or A B ihA ihB => simp [restr, evR_mkOr, ihA, ihB, DMFormula.eval]

lemma sz_restr_le (i : Fin n) (v : Bool) (φ : DMFormula n) :
    szR (restr i v φ) + cnt i φ ≤ φ.leaves := by
  induction φ with
  | lit j b =>
    by_cases h : j = i <;> simp [restr, h, szR, cnt, DMFormula.leaves]
  | and A B ihA ihB =>
    have := szR_mkAnd (restr i v A) (restr i v B)
    simp only [restr, cnt, DMFormula.leaves]; omega
  | or A B ihA ihB =>
    have := szR_mkOr (restr i v A) (restr i v B)
    simp only [restr, cnt, DMFormula.leaves]; omega

lemma lit_or (i : Fin n) (A : DMFormula n) :
    (∃ b, A = .lit i b) ∨ (¬ isLitI i A ∧ lf i A = 0 ∧ ∀ v c B, tm i v c A B = 0) := by
  cases A with
  | lit j b =>
    by_cases h : j = i
    · left; exact ⟨b, by rw [h]⟩
    · right; refine ⟨by simp [isLitI, h], by simp [lf, h], fun v c B => by simp [tm, h]⟩
  | and A B => right; exact ⟨by simp [isLitI], rfl, fun _ _ _ => rfl⟩
  | or A B => right; exact ⟨by simp [isLitI], rfl, fun _ _ _ => rfl⟩

lemma cnt_zero_sib (i : Fin n) (v : Bool) (φ : DMFormula n) (h : cnt i φ = 0) :
    sib i v φ = 0 := by
  induction φ with
  | lit j b => rfl
  | and A B ihA ihB =>
    simp only [cnt] at h
    simp only [sib]
    rcases lit_or i A with ⟨b, rfl⟩ | ⟨_, _, hA⟩
    · simp [cnt] at h
    rcases lit_or i B with ⟨b, rfl⟩ | ⟨_, _, hB⟩
    · simp [cnt] at h
    rw [ihA (by omega), ihB (by omega), hA, hB]
  | or A B ihA ihB =>
    simp only [cnt] at h
    simp only [sib]
    rcases lit_or i A with ⟨b, rfl⟩ | ⟨_, _, hA⟩
    · simp [cnt] at h
    rcases lit_or i B with ⟨b, rfl⟩ | ⟨_, _, hB⟩
    · simp [cnt] at h
    rw [ihA (by omega), ihB (by omega), hA, hB]

lemma sz_restr_good (i : Fin n) (v : Bool) (φ : DMFormula n) (hg : good i φ) :
    szR (restr i v φ) + cnt i φ + sib i v φ ≤ φ.leaves := by
  induction φ with
  | lit j b =>
    have := sz_restr_le i v (.lit j b)
    simp only [sib]; omega
  | and A B ihA ihB =>
    obtain ⟨gA, gB, hAB, hBA⟩ := hg
    have hm := szR_mkAnd (restr i v A) (restr i v B)
    have iA := ihA gA
    have iB := ihB gB
    simp only [restr, cnt, sib, DMFormula.leaves]
    rcases lit_or i A with ⟨b, rfl⟩ | ⟨_, _, tA⟩
    · have hB0 : cnt i B = 0 := hAB (by simp [isLitI])
      have sB := cnt_zero_sib i v B hB0
      rcases lit_or i B with ⟨b', rfl⟩ | ⟨_, _, tB⟩
      · simp [cnt] at hB0
      rw [tB, sB, hB0]
      have := sz_restr_le i v B
      cases b <;> cases v <;> simp [restr, lv, mkAnd, szR.eq_1, szR.eq_2, cnt, sib, tm, DMFormula.leaves] <;> omega
    rcases lit_or i B with ⟨b, rfl⟩ | ⟨_, _, tB⟩
    · have hA0 : cnt i A = 0 := hBA (by simp [isLitI])
      have sA := cnt_zero_sib i v A hA0
      rw [tA, sA, hA0]
      have := sz_restr_le i v A
      cases b <;> cases v <;>
        simp [restr, lv, mkAnd_false_r, mkAnd_true_r, szR.eq_1, szR.eq_2, cnt, sib, tm, DMFormula.leaves] <;> omega
    rw [tA, tB]; omega
  | or A B ihA ihB =>
    obtain ⟨gA, gB, hAB, hBA⟩ := hg
    have hm := szR_mkOr (restr i v A) (restr i v B)
    have iA := ihA gA
    have iB := ihB gB
    simp only [restr, cnt, sib, DMFormula.leaves]
    rcases lit_or i A with ⟨b, rfl⟩ | ⟨_, _, tA⟩
    · have hB0 : cnt i B = 0 := hAB (by simp [isLitI])
      have sB := cnt_zero_sib i v B hB0
      rcases lit_or i B with ⟨b', rfl⟩ | ⟨_, _, tB⟩
      · simp [cnt] at hB0
      rw [tB, sB, hB0]
      have := sz_restr_le i v B
      cases b <;> cases v <;> simp [restr, lv, mkOr, szR.eq_1, szR.eq_2, cnt, sib, tm, DMFormula.leaves] <;> omega
    rcases lit_or i B with ⟨b, rfl⟩ | ⟨_, _, tB⟩
    · have hA0 : cnt i A = 0 := hBA (by simp [isLitI])
      have sA := cnt_zero_sib i v A hA0
      rw [tA, sA, hA0]
      have := sz_restr_le i v A
      cases b <;> cases v <;>
        simp [restr, lv, mkOr_false_r, mkOr_true_r, szR.eq_1, szR.eq_2, cnt, sib, tm, DMFormula.leaves] <;> omega
    rw [tA, tB]; omega

lemma lf_le_tm (i : Fin n) (c : Bool) (A B : DMFormula n) :
    lf i A ≤ tm i false c A B + tm i true c A B := by
  rcases lit_or i A with ⟨b, rfl⟩ | ⟨_, hl, _⟩
  · have := leaves_pos B
    cases b <;> cases c <;> simp [lf, tm, lv] <;> omega
  · omega

lemma count_le (i : Fin n) (φ : DMFormula n) :
    cnt i φ ≤ sib i false φ + sib i true φ + lf i φ := by
  induction φ with
  | lit j b => simp [cnt, sib, lf]
  | and A B ihA ihB =>
    have h1 := lf_le_tm i false A B
    have h2 := lf_le_tm i false B A
    simp only [cnt, sib, lf]; omega
  | or A B ihA ihB =>
    have h1 := lf_le_tm i true A B
    have h2 := lf_le_tm i true B A
    simp only [cnt, sib, lf]; omega

lemma sum_cnt (φ : DMFormula n) : ∑ i : Fin n, cnt i φ = φ.leaves := by
  induction φ with
  | lit j b => simp [cnt, DMFormula.leaves]
  | and A B ihA ihB => simp [cnt, Finset.sum_add_distrib, ihA, ihB, DMFormula.leaves]
  | or A B ihA ihB => simp [cnt, Finset.sum_add_distrib, ihA, ihB, DMFormula.leaves]

lemma improve (i : Fin n) (φ : DMFormula n) (hg : ¬ good i φ) :
    ∃ r : Bool ⊕ DMFormula n, (∀ x, evR x r = φ.eval x) ∧ szR r < φ.leaves := by
  induction φ with
  | lit j b => exact absurd trivial hg
  | and A B ihA ihB =>
    simp only [good, not_and_or] at hg
    rcases hg with hA | hB | hAB | hBA
    · obtain ⟨r, he, hs⟩ := ihA hA
      refine ⟨mkAnd r (.inr B), fun x => ?_, ?_⟩
      · simp [evR_mkAnd, he, evR.eq_2, DMFormula.eval]
      · have := szR_mkAnd r (.inr B); simp only [szR.eq_2, DMFormula.leaves] at this ⊢; omega
    · obtain ⟨r, he, hs⟩ := ihB hB
      refine ⟨mkAnd (.inr A) r, fun x => ?_, ?_⟩
      · simp [evR_mkAnd, he, evR.eq_2, DMFormula.eval]
      · have := szR_mkAnd (.inr A) r; simp only [szR.eq_2, DMFormula.leaves] at this ⊢; omega
    · rw [not_imp] at hAB
      obtain ⟨hl, hc⟩ := hAB
      rcases lit_or i A with ⟨b, rfl⟩ | ⟨hn, _, _⟩
      · refine ⟨mkAnd (.inr (.lit i b)) (restr i b B), fun x => ?_, ?_⟩
        · rw [evR_mkAnd, evR_restr]
          by_cases h : x i = b
          · rw [← h, Function.update_eq_self]; rfl
          · have : (DMFormula.lit i b).eval x = false := by
              cases b <;> simp_all [DMFormula.eval]
            simp only [evR.eq_2, DMFormula.eval.eq_2, DMFormula.eval.eq_3, this, Bool.false_and]
        · have h1 := szR_mkAnd (.inr (.lit i b)) (restr i b B)
          have h2 := sz_restr_le i b B
          simp only [szR.eq_2, DMFormula.leaves] at h1 h2 ⊢; omega
      · exact absurd hl hn
    · rw [not_imp] at hBA
      obtain ⟨hl, hc⟩ := hBA
      rcases lit_or i B with ⟨b, rfl⟩ | ⟨hn, _, _⟩
      · refine ⟨mkAnd (restr i b A) (.inr (.lit i b)), fun x => ?_, ?_⟩
        · rw [evR_mkAnd, evR_restr]
          by_cases h : x i = b
          · rw [← h, Function.update_eq_self]; rfl
          · have : (DMFormula.lit i b).eval x = false := by
              cases b <;> simp_all [DMFormula.eval]
            simp only [evR.eq_2, DMFormula.eval.eq_2, DMFormula.eval.eq_3, this, Bool.and_false]
        · have h1 := szR_mkAnd (restr i b A) (.inr (.lit i b))
          have h2 := sz_restr_le i b A
          simp only [szR.eq_2, DMFormula.leaves] at h1 h2 ⊢; omega
      · exact absurd hl hn
  | or A B ihA ihB =>
    simp only [good, not_and_or] at hg
    rcases hg with hA | hB | hAB | hBA
    · obtain ⟨r, he, hs⟩ := ihA hA
      refine ⟨mkOr r (.inr B), fun x => ?_, ?_⟩
      · simp [evR_mkOr, he, evR.eq_2, DMFormula.eval]
      · have := szR_mkOr r (.inr B); simp only [szR.eq_2, DMFormula.leaves] at this ⊢; omega
    · obtain ⟨r, he, hs⟩ := ihB hB
      refine ⟨mkOr (.inr A) r, fun x => ?_, ?_⟩
      · simp [evR_mkOr, he, evR.eq_2, DMFormula.eval]
      · have := szR_mkOr (.inr A) r; simp only [szR.eq_2, DMFormula.leaves] at this ⊢; omega
    · rw [not_imp] at hAB
      obtain ⟨hl, hc⟩ := hAB
      rcases lit_or i A with ⟨b, rfl⟩ | ⟨hn, _, _⟩
      · refine ⟨mkOr (.inr (.lit i b)) (restr i (!b) B), fun x => ?_, ?_⟩
        · rw [evR_mkOr, evR_restr]
          by_cases h : x i = !b
          · rw [← h, Function.update_eq_self]; rfl
          · have : (DMFormula.lit i b).eval x = true := by
              cases b <;> simp_all [DMFormula.eval]
            simp only [evR.eq_2, DMFormula.eval.eq_2, DMFormula.eval.eq_3, this, Bool.true_or]
        · have h1 := szR_mkOr (.inr (.lit i b)) (restr i (!b) B)
          have h2 := sz_restr_le i (!b) B
          simp only [szR.eq_2, DMFormula.leaves] at h1 h2 ⊢; omega
      · exact absurd hl hn
    · rw [not_imp] at hBA
      obtain ⟨hl, hc⟩ := hBA
      rcases lit_or i B with ⟨b, rfl⟩ | ⟨hn, _, _⟩
      · refine ⟨mkOr (restr i (!b) A) (.inr (.lit i b)), fun x => ?_, ?_⟩
        · rw [evR_mkOr, evR_restr]
          by_cases h : x i = !b
          · rw [← h, Function.update_eq_self]; rfl
          · have : (DMFormula.lit i b).eval x = true := by
              cases b <;> simp_all [DMFormula.eval]
            simp only [evR.eq_2, DMFormula.eval.eq_2, DMFormula.eval.eq_3, this, Bool.or_true]
        · have h1 := szR_mkOr (restr i (!b) A) (.inr (.lit i b))
          have h2 := sz_restr_le i (!b) A
          simp only [szR.eq_2, DMFormula.leaves] at h1 h2 ⊢; omega
      · exact absurd hl hn

end PEqualNP.Outside.L_meta_171480_aux

open PEqualNP.Outside.L_meta_171480_aux in
theorem PEqualNP.Outside.L_meta_171480 : (
  ∀ (n L : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) →
    2 ≤ L → PEqualNP.MetaComplexity.HasLeafSize n f L → (∀ s : ℕ, s < L → ¬ PEqualNP.MetaComplexity.HasLeafSize n f s) →
    ∃ l : Fin n → Bool → ℕ,
      (∀ (i : Fin n) (v : Bool), (∀ x y : Fin n → Bool, f (Function.update x i v) = f (Function.update y i v)) ∨
        PEqualNP.MetaComplexity.HasLeafSize n (fun x : Fin n → Bool => f (Function.update x i v)) (l i v)) ∧
      ∑ i : Fin n, ∑ v : Bool, l i v ≤ (2 * n - 3) * L
  ) := by
  intro n L f hdep hL hS hmin
  obtain ⟨φ, hφl, hφe⟩ := hS
  have hgood : ∀ i, good i φ := by
    intro i
    by_contra hg
    obtain ⟨r, hre, hrs⟩ := improve i φ hg
    rcases r with c | ψ
    · obtain ⟨x, hx⟩ := hdep i
      apply hx
      rw [← hφe, ← hφe, ← hre, ← hre]
      rfl
    · exact hmin ψ.leaves (by simp only [szR.eq_2] at hrs; omega)
        ⟨ψ, le_rfl, fun x => by rw [← hφe]; exact hre x⟩
  have hLe : φ.leaves = L := by
    by_contra h
    exact hmin _ (by omega) ⟨φ, le_rfl, hφe⟩
  have hnl : ∀ i, lf i φ = 0 := by
    intro i
    cases φ with
    | lit j b => simp [PEqualNP.MetaComplexity.DMFormula.leaves] at hLe; omega
    | and A B => rfl
    | or A B => rfl
  refine ⟨fun i v => szR (restr i v φ), ?_, ?_⟩
  · intro i v
    have he : ∀ x, evR x (restr i v φ) = f (Function.update x i v) := fun x => by
      rw [evR_restr, hφe]
    rcases h : restr i v φ with c | ψ
    · left
      intro x y
      rw [← he, ← he, h]
      rfl
    · right
      rw [h] at he
      exact ⟨ψ, by show _ ≤ szR (restr i v φ); rw [h]; exact le_rfl, he⟩
  · have key : ∀ i : Fin n, ∑ v : Bool, szR (restr i v φ) + 3 * cnt i φ ≤ 2 * L := by
      intro i
      have h0 := sz_restr_good i false φ (hgood i)
      have h1 := sz_restr_good i true φ (hgood i)
      have hc := count_le i φ
      rw [hnl] at hc
      rw [Fintype.sum_bool]
      omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cnt, hLe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [Nat.sub_mul, show 2 * n * L = n * (2 * L) by ring]
    generalize n * (2 * L) = M at hsum ⊢
    beta_reduce
    omega
