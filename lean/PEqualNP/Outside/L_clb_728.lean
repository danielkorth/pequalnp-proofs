import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_728_aux

abbrev Q (b c : ℕ) := Fin b × (Fin c → Bool) × (Fin c → Bool) × Bool
abbrev V (b c : ℕ) := Bool ⊕ Q b c

def par {c : ℕ} (u v : Fin c → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun t => u t = true ∧ v t = true)).card)

def usable {b c : ℕ} (q : Q b c) : Prop :=
  (q.1.val = 0 → q.2.2.2 = par q.2.1 q.2.2.1) ∧ (q.1.val + 1 = b → q.2.2.2 = true)

def link {b c : ℕ} (q r : Q b c) : Prop :=
  (r.1.val = q.1.val + 1 ∧ r.2.2.2 = xor q.2.2.2 (par r.2.1 r.2.2.1)) ∨
  (q.1.val = r.1.val + 1 ∧ q.2.2.2 = xor r.2.2.2 (par q.2.1 q.2.2.1)) ∨
  q.1.val + 2 ≤ r.1.val ∨ r.1.val + 2 ≤ q.1.val

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (i : Fin b) : Fin c → Bool :=
  fun t => x (finProdFinEquiv (i, t))

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Prop
  | .inl a, .inl a' => a ≠ a' ∧ 0 < b
  | .inl a, .inr q => usable q ∧ (bif a then blk y q.1 = q.2.2.1 else blk x q.1 = q.2.1)
  | .inr q, .inl a => usable q ∧ (bif a then blk y q.1 = q.2.2.1 else blk x q.1 = q.2.1)
  | .inr q, .inr r => usable q ∧ usable r ∧ link q r

lemma adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w → Adj x y w v := by
  rcases v with a | q <;> rcases w with a' | r <;> simp only [Adj] <;> intro h
  · exact ⟨Ne.symm h.1, h.2⟩
  · exact h
  · exact h
  · unfold link at *; tauto

lemma adj_indep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w ↔ Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w ↔ Adj x y' v w) := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;>
    first
    | (left; intros; exact Iff.rfl)
    | (right; intros; exact Iff.rfl)

noncomputable def adjB {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) : Bool := by
  classical exact decide (Adj x y v w)

lemma adjB_iff {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    adjB x y v w = true ↔ Adj x y v w := by
  unfold adjB; simp

noncomputable def enc {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) : List Bool :=
  List.ofFn (fun p : Fin (N * N) =>
    adjB x y (σ (finProdFinEquiv.symm p).1) (σ (finProdFinEquiv.symm p).2))

lemma enc_length {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    (enc σ x y).length = N * N := by simp [enc]

lemma enc_getD_lt {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (p : ℕ)
    (hp : p < N * N) : (enc σ x y).getD p false =
      adjB x y (σ (finProdFinEquiv.symm ⟨p, hp⟩).1) (σ (finProdFinEquiv.symm ⟨p, hp⟩).2) := by
  simp [enc, List.getD_eq_getElem?_getD, hp]

lemma enc_getD {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (u v : Fin N) :
    (enc σ x y).getD (u.val * N + v.val) false = adjB x y (σ u) (σ v) := by
  have h : u.val * N + v.val < N * N := by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt u.isLt)
    rw [Nat.succ_mul] at this
    have := v.isLt
    omega
  have hs : finProdFinEquiv.symm (⟨u.val * N + v.val, h⟩ : Fin (N * N)) = (u, v) := by
    rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv_apply_val]; ring
  rw [enc_getD_lt σ x y _ h, hs]

lemma enc_indep {b c N : ℕ} (σ : Fin N ≃ V b c) (p : ℕ) :
    (∀ x x' y : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x' y).getD p false) ∨
    (∀ x y y' : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x y').getD p false) := by
  by_cases hp : p < N * N
  · rcases adj_indep (σ (finProdFinEquiv.symm ⟨p, hp⟩).1) (σ (finProdFinEquiv.symm ⟨p, hp⟩).2)
      with h | h
    · left; intro x x' y
      rw [enc_getD_lt σ _ _ _ hp, enc_getD_lt σ _ _ _ hp]
      exact Bool.eq_iff_iff.2 (by rw [adjB_iff, adjB_iff]; exact h x x' y)
    · right; intro x y y'
      rw [enc_getD_lt σ _ _ _ hp, enc_getD_lt σ _ _ _ hp]
      exact Bool.eq_iff_iff.2 (by rw [adjB_iff, adjB_iff]; exact h x y y')
  · left; intro x x' y
    rw [List.getD_eq_default _ _ (by rw [enc_length]; omega),
      List.getD_eq_default _ _ (by rw [enc_length]; omega)]

lemma clique_transfer {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
        (enc σ x y).getD (u.val * N + v.val) false = true) ↔
    (∃ T : Finset (V b c), T.card = k ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) := by
  constructor
  · rintro ⟨S, hS, hadj⟩
    refine ⟨S.map σ.toEmbedding, by simp [hS], ?_⟩
    intro p hp q hq hpq
    rw [Finset.mem_map_equiv] at hp hq
    have hne : σ.symm p ≠ σ.symm q := fun h => hpq (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hadj _ hp _ hq h
      rw [enc_getD, adjB_iff] at this; simpa using this
    · have := hadj _ hq _ hp h
      rw [enc_getD, adjB_iff] at this; simp at this; exact adj_symm _ _ _ _ this
  · rintro ⟨T, hT, hadj⟩
    refine ⟨T.map σ.symm.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map_equiv] at hu hv
    simp only [Equiv.symm_symm] at hu hv
    rw [enc_getD, adjB_iff]
    exact hadj _ hu _ hv (fun h => huv.ne (σ.injective h))

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + 2 * b * 4 ^ c := by
  have h4 : (4 : ℕ) ^ c = 2 ^ c * 2 ^ c := by rw [← mul_pow]; norm_num
  simp only [V, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, h4]
  ring

section core
variable {b c : ℕ} (x y : Fin (b * c) → Bool)

def nb (i : Fin b) : ℕ := (Finset.univ.filter (fun t => blk x i t = true ∧ blk y i t = true)).card

def nb' (k : ℕ) : ℕ := if h : k < b then nb x y ⟨k, h⟩ else 0

def pre (i : Fin b) : Bool := decide (Odd (∑ k ∈ Finset.range (i.val + 1), nb' x y k))

lemma total_eq : (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card =
    ∑ k ∈ Finset.range b, nb' x y k := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [nb', i.isLt, ↓reduceDIte, Fin.eta, nb]
  rw [Finset.card_filter]
  rfl

lemma pre_succ (i j : Fin b) (h : j.val = i.val + 1) :
    pre x y j = xor (pre x y i) (decide (Odd (nb x y j))) := by
  unfold pre
  have hj : nb' x y (i.val + 1) = nb x y j := by
    simp only [nb', ← h, j.isLt, ↓reduceDIte]
  simp only [h, Finset.sum_range_succ, hj, Nat.odd_add]
  by_cases h1 : Odd (∑ k ∈ Finset.range (i.val + 1), nb' x y k) <;>
    by_cases h2 : Odd (nb x y j) <;> simp [h2, ← Nat.not_odd_iff_even]

lemma pre_zero (i : Fin b) (h : i.val = 0) : pre x y i = decide (Odd (nb x y i)) := by
  unfold pre
  have hi : nb' x y 0 = nb x y i := by
    simp only [nb', ← h, i.isLt, ↓reduceDIte]
  rw [h, Finset.sum_range_one, hi]

lemma pre_last (i : Fin b) (h : i.val + 1 = b) : pre x y i =
    decide (Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card) := by
  unfold pre; rw [h, total_eq]

lemma core :
    (∃ T : Finset (V b c), T.card = b + 2 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) ↔
    Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card := by
  constructor
  · rintro ⟨T, hT, hadj⟩
    have hsum := Finset.card_toLeft_add_card_toRight (u := T)
    have hL : T.toLeft.card ≤ 2 := by simpa using Finset.card_le_univ T.toLeft
    have hinj : Set.InjOn (fun q : Q b c => q.1) T.toRight := by
      intro q hq r hr hqr
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_toRight] at hq hr
      have := hadj _ hq _ hr (fun h => hne (Sum.inr_injective h))
      simp only [Adj, link] at this
      have : q.1.val = r.1.val := congrArg Fin.val hqr
      omega
    have hR : T.toRight.card ≤ b := by
      simpa using Finset.card_le_card_of_injOn (fun q : Q b c => q.1)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _) hinj
    have hL2 : T.toLeft = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have hR2 : T.toRight.image (fun q : Q b c => q.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp; omega)
    have hA : Sum.inl false ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hB : Sum.inl true ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hb : 0 < b := (hadj _ hA _ hB (by simp)).2
    have hg : ∀ i : Fin b, ∃ q : Q b c, Sum.inr q ∈ T ∧ q.1 = i := by
      intro i
      have : i ∈ T.toRight.image (fun q : Q b c => q.1) := by rw [hR2]; exact Finset.mem_univ _
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 this
      exact ⟨q, Finset.mem_toRight.1 hq, hqi⟩
    choose g hgT hgi using hg
    have hgA : ∀ i, usable (g i) ∧ blk x i = (g i).2.1 := by
      intro i
      have := hadj _ hA _ (hgT i) (by simp)
      simp only [Adj, Bool.cond_false] at this
      rw [hgi] at this; exact this
    have hgB : ∀ i, blk y i = (g i).2.2.1 := by
      intro i
      have := hadj _ hB _ (hgT i) (by simp)
      simp only [Adj, Bool.cond_true] at this
      rw [hgi] at this; exact this.2
    have hpar : ∀ i, par (g i).2.1 (g i).2.2.1 = decide (Odd (nb x y i)) := by
      intro i; rw [← (hgA i).2, ← hgB i]; rfl
    have hs : ∀ k (hk : k < b), (g ⟨k, hk⟩).2.2.2 = pre x y ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [pre_zero x y _ rfl, ← hpar]
        exact (hgA _).1.1 (by rw [hgi])
      | succ k ih =>
        intro hk
        have hl := hadj _ (hgT ⟨k, by omega⟩) _ (hgT ⟨k + 1, hk⟩) (by
          intro h; have := congrArg (fun q => Fin.val q.1) (Sum.inr_injective h)
          simp only [hgi] at this; omega)
        simp only [Adj, link, hgi] at hl
        obtain ⟨-, -, hl⟩ := hl
        rcases hl with ⟨-, hl⟩ | ⟨h, -⟩ | h | h
        · rw [hl, ih, hpar]; exact (pre_succ x y _ _ rfl).symm
        · omega
        · omega
        · omega
    have hlast := (hgA ⟨b - 1, by omega⟩).1.2 (by rw [hgi]; simp; omega)
    rw [hs, pre_last x y _ (by simp; omega)] at hlast
    simpa using hlast
  · intro hodd
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hodd
      · exact h
    let f : Fin b → Q b c := fun i => (i, blk x i, blk y i, pre x y i)
    have finj : Function.Injective f := fun i j h => congrArg Prod.fst h
    have hus : ∀ i, usable (f i) := by
      intro i
      refine ⟨fun h0 => pre_zero x y i h0, fun hl => ?_⟩
      show pre x y i = true
      rw [pre_last x y i hl]; simpa using hodd
    refine ⟨(Finset.univ : Finset Bool).disjSum (Finset.univ.map ⟨f, finj⟩), ?_, ?_⟩
    · rw [Finset.card_disjSum]; simp; omega
    · intro p hp q hq hpq
      rcases p with a | p <;> rcases q with a' | q
      · exact ⟨fun h => hpq (congrArg _ h), hb⟩
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq
        refine ⟨hus i, ?_⟩
        cases a <;> rfl
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        refine ⟨hus i, ?_⟩
        cases a' <;> rfl
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        have hij : i.val ≠ j.val := fun h => hpq (by rw [Fin.ext h])
        refine ⟨hus i, hus j, ?_⟩
        unfold link
        simp only [f, Function.Embedding.coeFn_mk]
        rcases Nat.lt_trichotomy (j.val) (i.val + 1) with h | h | h
        · rcases Nat.lt_trichotomy (i.val) (j.val + 1) with h' | h' | h'
          · omega
          · exact Or.inr (Or.inl ⟨h', pre_succ x y j i h'⟩)
          · omega
        · exact Or.inl ⟨h, pre_succ x y i j h⟩
        · omega

end core

end PEqualNP.Outside.L_clb_728_aux

open PEqualNP.Outside.L_clb_728_aux in
theorem PEqualNP.Outside.L_clb_728 : (
  ∀ b c : ℕ, ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
    (∀ (x y : Fin (b * c) → Bool), (e x y).length = (2 + 2 * b * 4 ^ c) * (2 + 2 * b * 4 ^ c)) ∧
    (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
    ∀ (x y : Fin (b * c) → Bool),
      ((∃ S : Finset (Fin (2 + 2 * b * 4 ^ c)), S.card = b + 2 ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
          (e x y).getD (u.val * (2 + 2 * b * 4 ^ c) + v.val) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card)
  ) := by
  intro b c
  let σ : Fin (2 + 2 * b * 4 ^ c) ≃ V b c := (Fintype.equivFinOfCardEq (card_V b c)).symm
  refine ⟨enc σ, fun x y => enc_length σ x y, enc_indep σ, fun x y => ?_⟩
  rw [clique_transfer σ x y (b + 2)]
  exact core x y
