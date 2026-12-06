import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_749_aux

inductive Fm (n : ℕ) where
  | lit : Fin n → Fm n
  | conj : Fm n → Fm n → Fm n
  | disj : Fm n → Fm n → Fm n

def Fm.depth {n : ℕ} : Fm n → ℕ
  | .lit _ => 0
  | .conj a b => max a.depth b.depth + 1
  | .disj a b => max a.depth b.depth + 1

def eval {n : ℕ} (S : Finset (Fin n)) : Fm n → Prop
  | .lit i => i ∈ S
  | .conj a b => eval S a ∧ eval S b
  | .disj a b => eval S a ∨ eval S b

def lft {n : ℕ} : Fm n → Fm n
  | .lit i => .lit i
  | .conj a _ => a
  | .disj a _ => a

def rgt {n : ℕ} : Fm n → Fm n
  | .lit i => .lit i
  | .conj _ b => b
  | .disj _ b => b

def opOf {n : ℕ} : Fm n → Prop
  | .lit _ => True
  | .conj _ _ => True
  | .disj _ _ => False

def leaf {n : ℕ} : Fm n → Fin n
  | .lit i => i
  | .conj a _ => leaf a
  | .disj a _ => leaf a

def sub {n : ℕ} (F : Fm n) (j : ℕ) : Fm n :=
  if h : j ≤ 1 then F else if j % 2 = 0 then lft (sub F (j / 2)) else rgt (sub F (j / 2))
termination_by j
decreasing_by all_goals omega

lemma sub_one {n : ℕ} (F : Fm n) : sub F 1 = F := by
  rw [sub]; simp

lemma sub_ge2 {n : ℕ} (F : Fm n) (j : ℕ) (h : 2 ≤ j) :
    sub F j = if j % 2 = 0 then lft (sub F (j / 2)) else rgt (sub F (j / 2)) := by
  rw [sub]; simp only [show ¬ j ≤ 1 by omega, dite_false]

lemma sub_two_mul {n : ℕ} (F : Fm n) (j : ℕ) (h : 1 ≤ j) : sub F (2 * j) = lft (sub F j) := by
  rw [sub_ge2 F _ (by omega), show 2 * j / 2 = j by omega]; simp

lemma sub_two_mul_add_one {n : ℕ} (F : Fm n) (j : ℕ) (h : 1 ≤ j) :
    sub F (2 * j + 1) = rgt (sub F j) := by
  rw [sub_ge2 F _ (by omega), show (2 * j + 1) / 2 = j by omega]; simp [Nat.add_mod]

lemma depth_lft {n : ℕ} (F : Fm n) : (lft F).depth ≤ F.depth - 1 := by
  cases F with
  | lit i => simp [lft, Fm.depth]
  | conj a b => simp only [lft, Fm.depth]; have := le_max_left a.depth b.depth; omega
  | disj a b => simp only [lft, Fm.depth]; have := le_max_left a.depth b.depth; omega

lemma depth_rgt {n : ℕ} (F : Fm n) : (rgt F).depth ≤ F.depth - 1 := by
  cases F with
  | lit i => simp [rgt, Fm.depth]
  | conj a b => simp only [rgt, Fm.depth]; have := le_max_right a.depth b.depth; omega
  | disj a b => simp only [rgt, Fm.depth]; have := le_max_right a.depth b.depth; omega

lemma depth_sub {n : ℕ} (F : Fm n) :
    ∀ k j, 2 ^ k ≤ j → j < 2 ^ (k + 1) → (sub F j).depth ≤ F.depth - k := by
  intro k
  induction k with
  | zero =>
    intro j h1 h2
    have : j = 1 := by simp at h1 h2; omega
    subst this
    simp [sub_one]
  | succ k ih =>
    intro j h1 h2
    have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have e2 : 2 ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by rw [pow_succ, pow_succ]
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hj := ih (j / 2) (by omega) (by omega)
    rw [sub_ge2 F j (by omega)]
    split_ifs
    · have := depth_lft (sub F (j / 2)); omega
    · have := depth_rgt (sub F (j / 2)); omega

lemma embed {n : ℕ} (F : Fm n) (D : ℕ) (hD : F.depth ≤ D) (val : Finset (Fin n) → ℕ → Prop)
    (h1 : ∀ S j, 1 ≤ j → j < 2 ^ D → (val S j ↔ ((opOf (sub F j) ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ opOf (sub F j) ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (h2 : ∀ S j, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ leaf (sub F j) ∈ S))
    (S : Finset (Fin n)) : val S 1 ↔ eval S F := by
  have e : 2 ^ (D + 1) = 2 ^ D * 2 := pow_succ 2 D
  have hk : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have key : ∀ m j, 2 ^ (D + 1) - j = m → 1 ≤ j → j < 2 ^ (D + 1) →
      (val S j ↔ eval S (sub F j)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hm hj1 hj2
      by_cases hl : 2 ^ D ≤ j
      · rw [h2 S j hl hj2]
        have hd := depth_sub F D j hl hj2
        have h0 : (sub F j).depth = 0 := by omega
        generalize sub F j = G at h0 ⊢
        cases G with
        | lit i => simp [leaf, eval]
        | conj a b => simp [Fm.depth] at h0
        | disj a b => simp [Fm.depth] at h0
      · push Not at hl
        rw [h1 S j hj1 hl, ih _ (by omega) (2 * j) rfl (by omega) (by omega),
          ih _ (by omega) (2 * j + 1) rfl (by omega) (by omega), sub_two_mul F j hj1,
          sub_two_mul_add_one F j hj1]
        generalize sub F j = G
        cases G <;> simp [lft, rgt, opOf, eval]
  rw [key _ 1 rfl le_rfl (by omega), sub_one]

def Good {n : ℕ} (D : ℕ) (f : Finset (Fin n) → Prop) : Prop :=
  ∃ F : Fm n, F.depth ≤ D ∧ ∀ S, (eval S F ↔ f S)

def Good' {n : ℕ} (D : ℕ) (f : Finset (Fin n) → Prop) : Prop :=
  (∀ S, ¬ f S) ∨ Good D f

lemma good_mono {n : ℕ} {D D' : ℕ} {f : Finset (Fin n) → Prop} (h : Good D f) (hD : D ≤ D') :
    Good D' f := by
  obtain ⟨F, hF, eF⟩ := h
  exact ⟨F, le_trans hF hD, eF⟩

lemma good'_mono {n : ℕ} {D D' : ℕ} {f : Finset (Fin n) → Prop} (h : Good' D f) (hD : D ≤ D') :
    Good' D' f := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (good_mono h hD)

lemma good'_congr {n : ℕ} {D : ℕ} {f g : Finset (Fin n) → Prop} (hfg : ∀ S, (f S ↔ g S))
    (h : Good' D f) : Good' D g := by
  rcases h with h | ⟨F, hF, eF⟩
  · exact Or.inl (fun S hg => h S ((hfg S).2 hg))
  · exact Or.inr ⟨F, hF, fun S => (eF S).trans (hfg S)⟩

lemma good'_and {n : ℕ} {D : ℕ} {f g : Finset (Fin n) → Prop} (hf : Good' D f) (hg : Good' D g) :
    Good' (D + 1) (fun S => f S ∧ g S) := by
  rcases hf with hf | ⟨F, hF, eF⟩
  · exact Or.inl (fun S h => hf S h.1)
  rcases hg with hg | ⟨G, hG, eG⟩
  · exact Or.inl (fun S h => hg S h.2)
  refine Or.inr ⟨.conj F G, Nat.add_le_add_right (max_le hF hG) 1, fun S => ?_⟩
  simp only [eval, eF, eG]

lemma good'_or {n : ℕ} {D : ℕ} {f g : Finset (Fin n) → Prop} (hf : Good' D f) (hg : Good' D g) :
    Good' (D + 1) (fun S => f S ∨ g S) := by
  rcases hf with hf | ⟨F, hF, eF⟩
  · rcases hg with hg | ⟨G, hG, eG⟩
    · exact Or.inl (fun S h => h.elim (hf S) (hg S))
    · refine Or.inr ⟨G, le_trans hG (Nat.le_succ D), fun S => ?_⟩
      have := hf S
      rw [eG S]; tauto
  rcases hg with hg | ⟨G, hG, eG⟩
  · refine Or.inr ⟨F, le_trans hF (Nat.le_succ D), fun S => ?_⟩
    have := hg S
    rw [eF S]; tauto
  refine Or.inr ⟨.disj F G, Nat.add_le_add_right (max_le hF hG) 1, fun S => ?_⟩
  simp only [eval, eF, eG]

lemma good'_const_and {n : ℕ} {D : ℕ} {g : Finset (Fin n) → Prop} (Q : Prop) (hg : Good' D g) :
    Good' D (fun S => Q ∧ g S) := by
  by_cases hQ : Q
  · exact good'_congr (fun S => by simp [hQ]) hg
  · exact Or.inl (fun S h => hQ h.1)

lemma split_card {ι : Type} [DecidableEq ι] (k : ℕ) (T : Finset ι) (h : T.card ≤ 2 ^ (k + 1)) :
    ∃ A B : Finset ι, T = A ∪ B ∧ Disjoint A B ∧ A.card ≤ 2 ^ k ∧ B.card ≤ 2 ^ k := by
  obtain ⟨A, hAT, hA⟩ := Finset.exists_subset_card_eq (min_le_left T.card (2 ^ k))
  refine ⟨A, T \ A, (Finset.union_sdiff_of_subset hAT).symm, Finset.disjoint_sdiff, ?_, ?_⟩
  · rw [hA]; exact min_le_right _ _
  · have e1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hc := Finset.card_sdiff_add_card_eq_card hAT
    have hm := min_le_left T.card (2 ^ k)
    have hm2 : min T.card (2 ^ k) = T.card ∨ min T.card (2 ^ k) = 2 ^ k := by omega
    omega

lemma good'_bigOr {n : ℕ} {ι : Type} [DecidableEq ι] (D : ℕ) (fs : ι → Finset (Fin n) → Prop) :
    ∀ k (T : Finset ι), T.card ≤ 2 ^ k → (∀ t ∈ T, Good' D (fs t)) →
      Good' (D + k) (fun S => ∃ t ∈ T, fs t S) := by
  intro k
  induction k with
  | zero =>
    intro T hT h
    simp only [pow_zero] at hT
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      exact Or.inl (fun S hS => by simp at hS)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact good'_congr (fun S => by simp) (h a (Finset.mem_singleton_self a))
  | succ k ih =>
    intro T hT h
    obtain ⟨A, B, rfl, -, hA, hB⟩ := split_card k T hT
    have hA' := ih A hA (fun t ht => h t (Finset.mem_union_left B ht))
    have hB' := ih B hB (fun t ht => h t (Finset.mem_union_right A ht))
    have := good'_or hA' hB'
    refine good'_congr (fun S => ?_) this
    simp only [Finset.mem_union]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, Or.inl ht, h⟩
      · exact ⟨t, Or.inr ht, h⟩
    · rintro ⟨t, ht | ht, h⟩
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨t, ht, h⟩

def fc {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) (U : Finset (Fin n)) (c : ℕ) (r : ZMod P)
    (S : Finset (Fin n)) : Prop :=
  ∃ s, s ⊆ S ∧ s ⊆ U ∧ s.card = c ∧ ∑ i ∈ s, (lab i : ZMod P) = r

lemma fc_zero {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) (U : Finset (Fin n)) (r : ZMod P)
    (S : Finset (Fin n)) : fc lab P U 0 r S ↔ r = 0 := by
  constructor
  · rintro ⟨s, -, -, hc, hs⟩
    rw [Finset.card_eq_zero] at hc
    subst hc
    simpa using hs.symm
  · rintro rfl
    exact ⟨∅, Finset.empty_subset _, Finset.empty_subset _, rfl, by simp⟩

lemma fc_split {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) [NeZero P] (U1 U2 : Finset (Fin n))
    (hd : Disjoint U1 U2) (c : ℕ) (r : ZMod P) (S : Finset (Fin n)) :
    fc lab P (U1 ∪ U2) c r S ↔ ∃ x ∈ Finset.range (c + 1) ×ˢ (Finset.univ : Finset (ZMod P)),
      fc lab P U1 x.1 x.2 S ∧ fc lab P U2 (c - x.1) (r - x.2) S := by
  constructor
  · rintro ⟨s, hsS, hsU, hc, hr⟩
    have hs : s = s ∩ U1 ∪ s ∩ U2 := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsU]
    have hd' : Disjoint (s ∩ U1) (s ∩ U2) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    have hcard : (s ∩ U1).card + (s ∩ U2).card = c := by
      rw [← Finset.card_union_of_disjoint hd', ← hs, hc]
    have hsum : ∑ i ∈ s ∩ U1, (lab i : ZMod P) + ∑ i ∈ s ∩ U2, (lab i : ZMod P) = r := by
      rw [← Finset.sum_union hd', ← hs, hr]
    refine ⟨((s ∩ U1).card, ∑ i ∈ s ∩ U1, (lab i : ZMod P)), ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    · exact ⟨s ∩ U1, le_trans Finset.inter_subset_left hsS, Finset.inter_subset_right, rfl, rfl⟩
    · refine ⟨s ∩ U2, le_trans Finset.inter_subset_left hsS, Finset.inter_subset_right,
        by simp only; omega, ?_⟩
      simp only
      rw [← hsum]; ring
  · rintro ⟨⟨c1, r1⟩, hx, ⟨s1, h1S, h1U, h1c, h1r⟩, ⟨s2, h2S, h2U, h2c, h2r⟩⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hx
    simp only at h1c h1r h2c h2r
    have hd' : Disjoint s1 s2 :=
      Finset.disjoint_of_subset_left h1U (Finset.disjoint_of_subset_right h2U hd)
    refine ⟨s1 ∪ s2, Finset.union_subset h1S h2S, Finset.union_subset_union h1U h2U, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd']; omega
    · rw [Finset.sum_union hd', h1r, h2r]; ring

lemma card_terms (l c P : ℕ) [NeZero P] (hc : c ≤ l) :
    (Finset.range (c + 1) ×ˢ (Finset.univ : Finset (ZMod P))).card ≤
      2 ^ (Nat.clog 2 (l + 1) + Nat.clog 2 P) := by
  rw [Finset.card_product, Finset.card_range, Finset.card_univ, ZMod.card, pow_add]
  exact Nat.mul_le_mul (le_trans (by omega) (Nat.le_pow_clog one_lt_two _))
    (Nat.le_pow_clog one_lt_two _)

lemma main_ind {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) [NeZero P] (l : ℕ) :
    ∀ k (U : Finset (Fin n)), U.card ≤ 2 ^ k → ∀ c, 1 ≤ c → c ≤ l → ∀ r : ZMod P,
      Good' (k * (Nat.clog 2 (l + 1) + Nat.clog 2 P + 1)) (fc lab P U c r) := by
  intro k
  induction k with
  | zero =>
    intro U hU c hc1 hcl r
    simp only [pow_zero] at hU
    rw [zero_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hU with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      refine Or.inl (fun S ⟨s, _, hsU, hsc, _⟩ => ?_)
      rw [Finset.subset_empty] at hsU
      subst hsU
      simp at hsc
      omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      by_cases hq : c = 1 ∧ (lab a : ZMod P) = r
      · obtain ⟨rfl, hr⟩ := hq
        refine Or.inr ⟨.lit a, le_rfl, fun S => ?_⟩
        simp only [eval]
        constructor
        · intro ha
          exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, le_rfl, rfl, by simpa using hr⟩
        · rintro ⟨s, hsS, hsU, hsc, -⟩
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hsc
          have := Finset.singleton_subset_iff.mp hsU
          rw [Finset.mem_singleton] at this
          subst this
          exact Finset.singleton_subset_iff.mp hsS
      · refine Or.inl (fun S ⟨s, _, hsU, hsc, hsr⟩ => hq ?_)
        rcases Finset.subset_singleton_iff.mp hsU with rfl | rfl
        · simp at hsc; omega
        · simp at hsc hsr
          exact ⟨hsc.symm, hsr⟩
  | succ k ih =>
    intro U hU c hc1 hcl r
    obtain ⟨U1, U2, rfl, hd, hU1, hU2⟩ := split_card k U hU
    have hterm : ∀ x ∈ Finset.range (c + 1) ×ˢ (Finset.univ : Finset (ZMod P)),
        Good' (k * (Nat.clog 2 (l + 1) + Nat.clog 2 P + 1) + 1)
          (fun S => fc lab P U1 x.1 x.2 S ∧ fc lab P U2 (c - x.1) (r - x.2) S) := by
      rintro ⟨c1, r1⟩ hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hx
      simp only
      by_cases h0 : c1 = 0
      · subst h0
        refine good'_mono (good'_congr (fun S => ?_)
          (good'_const_and (r1 = 0) (ih U2 hU2 c hc1 hcl (r - r1)))) (Nat.le_succ _)
        rw [fc_zero, Nat.sub_zero]
      by_cases hcc : c1 = c
      · subst hcc
        refine good'_mono (good'_congr (fun S => ?_)
          (good'_const_and (r - r1 = 0) (ih U1 hU1 c1 hc1 hcl r1))) (Nat.le_succ _)
        rw [Nat.sub_self, fc_zero, and_comm]
      · exact good'_and (ih U1 hU1 c1 (by omega) (by omega) r1)
          (ih U2 hU2 (c - c1) (by omega) (by omega) (r - r1))
    have hb := good'_bigOr _ _ _ _ (card_terms l c P hcl) hterm
    refine good'_mono (good'_congr (fun S => (fc_split lab P U1 U2 hd c r S).symm) hb) ?_
    rw [Nat.succ_mul]
    omega

lemma cast_iff {n : ℕ} (lab : Fin n → ℕ) (P : ℕ) (s : Finset (Fin n)) :
    (∑ i ∈ s, (lab i : ZMod P)) = 0 ↔ (∑ i ∈ s, lab i) % P = 0 := by
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

end PEqualNP.Outside.L_clb_749_aux

open PEqualNP.Outside.L_clb_749_aux in
theorem PEqualNP.Outside.L_clb_749 : (
  ∀ (n l P : ℕ) (lab : Fin n → ℕ), 1 ≤ l → 1 ≤ P →
    (∃ s : Finset (Fin n), s.card = l ∧ (∑ i ∈ s, lab i) % P = 0) →
    ∃ (D : ℕ) (op : ℕ → Prop) (lit : ℕ → Fin n),
      D ≤ Nat.clog 2 n * (Nat.clog 2 (l + 1) + Nat.clog 2 P + 1) ∧
      ∀ val : Finset (Fin n) → ℕ → Prop,
        (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
          (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
            (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
        (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ lit j ∈ S)) →
        ∀ S : Finset (Fin n),
          (val S 1 ↔ ∃ s : Finset (Fin n), s ⊆ S ∧ s.card = l ∧ (∑ i ∈ s, lab i) % P = 0)
  ) := by
  intro n l P lab hl hP hex
  have : NeZero P := ⟨by omega⟩
  have hU : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ Nat.clog 2 n := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_pow_clog one_lt_two n
  rcases main_ind lab P l (Nat.clog 2 n) Finset.univ hU l hl le_rfl 0 with hf | ⟨F, hF, eF⟩
  · exfalso
    obtain ⟨s, hs, hsum⟩ := hex
    exact hf Finset.univ ⟨s, Finset.subset_univ s, Finset.subset_univ s, hs,
      (cast_iff lab P s).mpr hsum⟩
  · refine ⟨_, fun j => opOf (sub F j), fun j => leaf (sub F j), le_rfl, ?_⟩
    intro val h1 h2 S
    rw [embed F _ hF val h1 h2 S, eF S]
    constructor
    · rintro ⟨s, hsS, -, hc, hr⟩
      exact ⟨s, hsS, hc, (cast_iff lab P s).mp hr⟩
    · rintro ⟨s, hsS, hc, hr⟩
      exact ⟨s, hsS, Finset.subset_univ s, hc, (cast_iff lab P s).mpr hr⟩
