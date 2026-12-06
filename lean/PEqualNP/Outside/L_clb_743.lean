import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_743_aux

theorem rect {X Y : Type*} {d : ℕ} (P : X → Y → Fin d → Bool)
    (hP : ∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y', (∀ u < t, P x y u = w u) → (∀ u < t, P x y' u = w u) → P x y t = P x y' t) ∨
      (∀ x x' y, (∀ u < t, P x y u = w u) → (∀ u < t, P x' y u = w u) → P x y t = P x' y t))
    (x x' : X) (y y' : Y) (w : Fin d → Bool) (h1 : P x y = w) (h2 : P x' y' = w) :
    P x y' = w := by
  have key : ∀ i : ℕ, ∀ t : Fin d, t.val = i → P x y' t = w t := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro t ht
      have hpre : ∀ u < t, P x y' u = w u := fun u hu =>
        ih u.val (by rw [← ht]; exact hu) u rfl
      rcases hP t w with hA | hB
      · rw [← hA x y y' (fun u _ => by rw [h1]) hpre, h1]
      · rw [hB x x' y' hpre (fun u _ => by rw [h2]), h2]
  funext t
  exact key t.val t rfl

end PEqualNP.Outside.L_clb_743_aux

open PEqualNP.Outside.L_clb_743_aux in
theorem PEqualNP.Outside.L_clb_743 : (
  ∀ (n l g τ ρ m N α : ℕ) (A : Finset (Fin n) → Finset (Fin n) → Fin τ → Bool)
      (φ ψ : (Fin τ → Bool) → Finset (Fin n) → Finset (Fin m)) (f : (Fin τ → Bool) → Finset (Fin m) → Prop)
      (R : (Fin τ → Bool) → Finset (Fin m))
      (Bt : (Fin τ → Bool) → Fin m → Finset (Fin n) → Finset (Fin n) → Fin ρ → Bool)
      (o : (Fin τ → Bool) → Fin m → (Fin ρ → Bool) → Fin n),
    (∀ t : Fin τ, ∀ w : Fin τ → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, A x y u = w u) → (∀ u < t, A x y' u = w u) →
        A x y t = A x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, A x y u = w u) → (∀ u < t, A x' y u = w u) →
        A x y t = A x' y t)) →
    (∀ (v : Fin τ → Bool) (k : Fin m), ∀ t : Fin ρ, ∀ w : Fin ρ → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, Bt v k x y u = w u) → (∀ u < t, Bt v k x y' u = w u) →
        Bt v k x y t = Bt v k x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, Bt v k x y u = w u) → (∀ u < t, Bt v k x' y u = w u) →
        Bt v k x y t = Bt v k x' y t)) →
    (∀ (v : Fin τ → Bool) (s s' : Finset (Fin m)), s ⊆ s' → f v s → f v s') →
    (∀ (v : Fin τ → Bool) (s : Finset (Fin m)), f v s ↔ f v (s ∩ R v)) →
    (∀ v : Fin τ → Bool, (R v).card ≤ N) →
    (∀ x y : Finset (Fin n), x.card = l → y.card = l + g →
      f (A x y) (φ (A x y) x) ∧ ¬ f (A x y) (ψ (A x y) y)) →
    (∀ x y : Finset (Fin n), x.card = l → y.card = l + g → (x \ y).card = 1 →
      ∀ k : Fin m, k ∈ φ (A x y) x → k ∉ ψ (A x y) y →
        o (A x y) k (Bt (A x y) k x y) ∈ x ∧ o (A x y) k (Bt (A x y) k x y) ∉ y) →
    (∀ S : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ S, p.1.card = l ∧ p.2.card = l + g ∧ p.1 ⊆ p.2) →
      (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) → S.card ≤ α) →
    Nat.choose n l * Nat.choose (n - l) g ≤ 2 ^ τ * N * 2 ^ ρ * 2 * α
  ) := by
  intro n l g τ ρ m N α A φ ψ f R Bt o hA hB hmono hR hRN hfx hout hS
  classical
  set Pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ ×ˢ Finset.univ).filter
      (fun p => p.1.card = l ∧ p.2.card = l + g ∧ p.1 ⊆ p.2) with hPairs
  have hmem : ∀ p, p ∈ Pairs ↔ (p.1.card = l ∧ p.2.card = l + g ∧ p.1 ⊆ p.2) := by
    intro p; simp [Pairs]
  have hlow : Nat.choose n l * Nat.choose (n - l) g ≤ Pairs.card := by
    have h1 : ((Finset.univ.powersetCard l).sigma
        (fun x : Finset (Fin n) => (Finset.univ \ x).powersetCard g)).card
        = Nat.choose n l * Nat.choose (n - l) g := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => Nat.choose (n - l) g)]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      · intro x hx
        rw [Finset.mem_powersetCard] at hx
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hx.1, Finset.card_univ,
          Fintype.card_fin, hx.2]
    rw [← h1]
    apply Finset.card_le_card_of_injOn (fun s => (s.1, s.1 ∪ s.2))
    · rintro ⟨x, z⟩ hs
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
        Finset.mem_powersetCard] at hs
      rw [Finset.mem_coe, hmem]
      refine ⟨hs.1.2, ?_, Finset.subset_union_left⟩
      have hd : Disjoint x z := by
        rw [Finset.disjoint_left]
        intro a hax haz
        have := hs.2.1 haz
        simp [hax] at this
      simp only
      rw [Finset.card_union_of_disjoint hd, hs.1.2, hs.2.2]
    · rintro ⟨x, z⟩ hs ⟨x', z'⟩ hs' heq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
        Finset.mem_powersetCard] at hs hs'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, h2⟩ := heq
      have hd : ∀ z : Finset (Fin n), z ⊆ Finset.univ \ x → Disjoint x z := by
        intro z hz
        rw [Finset.disjoint_left]
        intro a hax haz
        have := hz haz
        simp [hax] at this
      have : z = z' := by
        rw [← Finset.union_sdiff_cancel_left (hd z hs.2.1),
          ← Finset.union_sdiff_cancel_left (hd z' hs'.2.1), h2]
      subst this
      rfl
  have hk0 : ∀ p ∈ Pairs, ∃ k : Fin m, k ∈ R (A p.1 p.2) ∧ k ∈ φ (A p.1 p.2) p.1 ∧
      k ∉ ψ (A p.1 p.2) p.2 := by
    intro p hp
    rw [hmem] at hp
    obtain ⟨hf1, hf2⟩ := hfx p.1 p.2 hp.1 hp.2.1
    by_contra hcon
    apply hf2
    apply hmono _ (φ (A p.1 p.2) p.1 ∩ R (A p.1 p.2))
    · intro k hk
      rw [Finset.mem_inter] at hk
      by_contra hk'
      exact hcon ⟨k, hk.2, hk.1, hk'⟩
    · exact (hR _ _).mp hf1
  have hmain : Pairs.card ≤ 2 ^ τ * N * 2 ^ ρ * 2 * α := by
    by_cases hne : Nonempty (Fin m)
    swap
    · have : Pairs = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨k, _⟩ := hk0 p hp
        exact hne ⟨k⟩
      rw [this]; simp
    obtain ⟨k00⟩ := hne
    have hk : ∀ p : Finset (Fin n) × Finset (Fin n), ∃ k : Fin m, p ∈ Pairs →
        (k ∈ R (A p.1 p.2) ∧ k ∈ φ (A p.1 p.2) p.1 ∧ k ∉ ψ (A p.1 p.2) p.2) := by
      intro p
      by_cases hp : p ∈ Pairs
      · obtain ⟨k, hk⟩ := hk0 p hp
        exact ⟨k, fun _ => hk⟩
      · exact ⟨k00, fun h => absurd h hp⟩
    choose kf hkf using hk
    let cls : Finset (Fin n) × Finset (Fin n) → (Fin τ → Bool) × Fin m × (Fin ρ → Bool) × Bool :=
      fun p => (A p.1 p.2, kf p, Bt (A p.1 p.2) (kf p) p.1 p.2,
        decide (o (A p.1 p.2) (kf p) (Bt (A p.1 p.2) (kf p) p.1 p.2) ∈ p.1))
    have hfib : ∀ b ∈ Pairs.image cls, (Pairs.filter (fun p => cls p = b)).card ≤ α := by
      intro b _
      apply hS
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact (hmem p).mp hp.1
      · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq hcard
        rw [Finset.mem_filter] at hp hq
        have heq : cls (x, y) = cls (x', y') := hp.2.trans hq.2.symm
        have hpP := hp.1
        have hqP := hq.1
        have hpk := hkf _ hpP
        have hqk := hkf _ hqP
        rw [hmem] at hpP hqP
        simp only [cls, Prod.mk.injEq] at heq hpk hqk hpP hqP hcard
        obtain ⟨hv, hkk, hw, hbit⟩ := heq
        set v := A x y with hvdef
        set k := kf (x, y) with hkdef
        set w := Bt v k x y with hwdef
        have hAv : A x y' = v := rect A hA x x' y y' v rfl hv.symm
        rw [← hkk] at hqk hw
        rw [← hv] at hqk hw
        have hBw : Bt v k x y' = w := rect (Bt v k) (hB v k) x x' y y' w rfl hw.symm
        have ho := hout x y' hpP.1 hqP.2.1 hcard k (by rw [hAv]; exact hpk.2.1)
          (by rw [hAv]; exact hqk.2.2)
        rw [hAv, hBw] at ho
        rw [← hkk, ← hv, ← hw] at hbit
        have h1 : o v k w ∈ x' := by
          have := ho.1
          simp only [this, decide_true] at hbit
          exact of_decide_eq_true hbit.symm
        exact ho.2 (hqP.2.2 h1)
    have hcnt := Finset.card_le_mul_card_image Pairs α hfib
    have himg : (Pairs.image cls).card ≤ 2 ^ τ * N * 2 ^ ρ * 2 := by
      have hsub : Pairs.image cls ⊆ (Finset.univ : Finset (Fin τ → Bool)).biUnion
          (fun v => ({v} : Finset (Fin τ → Bool)) ×ˢ R v ×ˢ
            (Finset.univ : Finset (Fin ρ → Bool)) ×ˢ (Finset.univ : Finset Bool)) := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨p, hp, rfl⟩ := hc
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true, cls]
        exact ⟨_, rfl, (hkf p hp).1⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      calc ∑ v : Fin τ → Bool, (({v} : Finset (Fin τ → Bool)) ×ˢ R v ×ˢ
            (Finset.univ : Finset (Fin ρ → Bool)) ×ˢ (Finset.univ : Finset Bool)).card
          ≤ ∑ _v : Fin τ → Bool, N * 2 ^ ρ * 2 := by
            apply Finset.sum_le_sum
            intro v _
            simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_mul]
            rw [mul_assoc N]
            exact Nat.mul_le_mul_right _ (hRN v)
        _ = 2 ^ τ * N * 2 ^ ρ * 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
            ring
    calc Pairs.card ≤ α * (Pairs.image cls).card := hcnt
      _ ≤ α * (2 ^ τ * N * 2 ^ ρ * 2) := Nat.mul_le_mul_left _ himg
      _ = 2 ^ τ * N * 2 ^ ρ * 2 * α := by ring
  exact hlow.trans hmain
