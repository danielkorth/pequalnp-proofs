import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26121_aux

def naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

def minl : List (List ℕ) → Prop := fun F =>
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d

def sq : List (List ℕ) → Prop := fun F =>
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

def cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
  Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []

def varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

def z0 : List (List ℕ) → Prop := fun F =>
  ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card

def mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
  F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))

def Cl0 : List (List ℕ) :=
  [[10, 3, 5], [0, 3, 9], [10, 1, 4, 9], [6, 0, 4], [7, 9, 11], [2, 0, 7, 10], [3, 4, 7, 8]]

def val (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

abbrev naeM (C : List ℕ) (A : ℕ → Bool) : Prop := ∃ x ∈ C, ∃ y ∈ C, val A x ≠ val A y

def Aof (L : List Bool) : ℕ → Bool := fun v => L.getD v false

def allBL : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBL k).flatMap (fun L => [false :: L, true :: L])

theorem mem_allBL : ∀ (k : ℕ) (L : List Bool), L.length = k → L ∈ allBL k := by
  intro k
  induction k with
  | zero => intro L hL; simp_all [allBL]
  | succ k ih =>
    intro L hL
    cases L with
    | nil => simp at hL
    | cons b L =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      simp only [allBL, List.mem_flatMap]
      refine ⟨L, ih L hL, ?_⟩
      cases b <;> simp

theorem getD_lt {C : List ℕ} {p d : ℕ} (hp : p < C.length) : C.getD p d = C[p] := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem getD_mem {C : List ℕ} {p : ℕ} (hp : p < C.length) : C.getD p 0 ∈ C := by
  rw [getD_lt hp]; exact List.getElem_mem hp

theorem naeL_iff (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :
    naeL F A c ↔ naeM (F.getD c []) A := by
  unfold naeL naeM
  generalize F.getD c [] = C
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨C.getD p 0, getD_mem hp, C.getD q 0, getD_mem hq, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
    exact ⟨p, hp, q, hq, by rw [getD_lt hp, getD_lt hq]; exact h⟩

theorem naeM_congr {C : List ℕ} {A A' : ℕ → Bool} (h : ∀ x ∈ C, A (x / 2) = A' (x / 2)) :
    naeM C A ↔ naeM C A' := by
  unfold naeM val
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hy, by rw [← h x hx, ← h y hy]; exact hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hy, by rw [h x hx, h y hy]; exact hxy⟩

def rn (φ : ℕ → ℕ) (l : ℕ) : ℕ := 2 * φ (l / 2) + l % 2

theorem rn_div (φ : ℕ → ℕ) (l : ℕ) : rn φ l / 2 = φ (l / 2) := by unfold rn; omega

theorem rn_mod (φ : ℕ → ℕ) (l : ℕ) : rn φ l % 2 = l % 2 := by unfold rn; omega

theorem naeM_map (C : List ℕ) (B : ℕ → Bool) (φ : ℕ → ℕ) :
    naeM (C.map (rn φ)) B ↔ naeM C (fun x => B (φ x)) := by
  simp [naeM, val, rn_div, rn_mod]

theorem getD_map_list (F : List (List ℕ)) (f : ℕ → ℕ) (c : ℕ) :
    (F.map (List.map f)).getD c [] = (F.getD c []).map f := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases F[c]? <;> rfl

theorem varsL_mem (F : List (List ℕ)) (Y : Finset ℕ) (x : ℕ) :
    x ∈ varsL F Y ↔ ∃ c ∈ Y, ∃ l ∈ F.getD c [], l / 2 = x := by
  simp only [varsL, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    exact ⟨c, hc, _, getD_mem hp, rfl⟩
  · rintro ⟨c, hc, l, hl, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
    exact ⟨c, hc, p, hp, by rw [getD_lt hp]⟩

theorem z0_rename (F : List (List ℕ)) (σ : ℕ → ℕ) (hσ : Function.Injective σ) :
    z0 F → z0 (F.map (List.map (rn σ))) := by
  rintro ⟨X, hX, hun, hh⟩
  refine ⟨X, by simpa using hX, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    apply hun
    refine ⟨fun x => B (σ x), fun c hc => ?_⟩
    have := hB c hc
    rw [naeL_iff, getD_map_list, naeM_map] at this
    rwa [naeL_iff]
  · intro Y hY
    have e : varsL (F.map (List.map (rn σ))) Y = (varsL F Y).image σ := by
      ext x
      simp only [varsL_mem, getD_map_list, Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨c, hc, l', ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨l / 2, ⟨c, hc, l, hl, rfl⟩, (rn_div σ l).symm⟩
      · rintro ⟨y, ⟨c, hc, l, hl, rfl⟩, rfl⟩
        exact ⟨c, hc, rn σ l, ⟨l, hl, rfl⟩, rn_div σ l⟩
    rw [e, Finset.card_image_of_injective _ hσ]
    exact hh Y hY

abbrev z0P (F : List (List ℕ)) : Prop :=
  ∀ X ∈ (Finset.range 7).powerset, (∃ L ∈ allBL 6, ∀ c ∈ X, naeM (F.getD c []) (Aof L)) ∨
    (∃ Y ∈ X.powerset, (varsL F Y).card < Y.card)

theorem not_z0 (F : List (List ℕ)) (hl : F.length = 7) (h : z0P F) : ¬ z0 F := by
  rintro ⟨X, hX, hun, hh⟩
  rw [hl] at hX
  rcases h X (Finset.mem_powerset.2 hX) with ⟨L, -, hL⟩ | ⟨Y, hY, hlt⟩
  · exact hun ⟨Aof L, fun c hc => (naeL_iff _ _ _).2 (hL c hc)⟩
  · exact absurd (hh Y (Finset.mem_powerset.1 hY)) (not_le.2 hlt)

theorem z0P_Cl : z0P Cl0 := by decide +kernel

theorem cl_lt : ∀ c, c < 7 → ∀ x ∈ Cl0.getD c [], x < 12 := by decide

theorem cl_nodup : ∀ c, c < 7 → ((Cl0.getD c []).map (· / 2)).Nodup := by decide

theorem cl_all : ∀ C ∈ Cl0, ∀ l ∈ C, l / 2 < 6 := by decide

theorem shapeCl : ∀ c : ℕ, c < Cl0.length → (2 ≤ (Cl0.getD c []).length ∧
       (∀ p : ℕ, p < (Cl0.getD c []).length → ((Cl0.getD c []).getD p 0 / 2 < 6 ∧
          (∀ q : ℕ, q < p → (Cl0.getD c []).getD q 0 / 2 ≠ (Cl0.getD c []).getD p 0 / 2)))) := by
  decide

theorem covCl : ∀ v : ℕ, v < 6 → ∃ c : ℕ, c < Cl0.length ∧ ∃ p : ℕ, p < (Cl0.getD c []).length ∧
    (Cl0.getD c []).getD p 0 / 2 = v := by
  decide

theorem badCl : bad Cl0 := by
  rintro ⟨A, hA⟩
  have key : ∀ L ∈ allBL 6, ∃ c, c < 7 ∧ ¬ naeM (Cl0.getD c []) (Aof L) := by decide +kernel
  obtain ⟨c, hc, hn⟩ := key ((List.range 6).map A) (mem_allBL _ _ (by simp))
  apply hn
  refine (naeM_congr ?_).1 ((naeL_iff _ _ _).1 (hA c hc))
  intro x hx
  have := cl_lt c hc x hx
  simp only [Aof, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show x / 2 < 6 by omega)]
  rfl

def tabT : List (List Bool) := [[false, false, false, true, false, true], [false, true, false, true, true, false], [false, false, true, false, false, true], [false, false, false, false, true, false], [false, false, true, false, false, false], [false, false, false, true, false, false], [false, false, true, false, true, false]]

theorem minlCl : minl Cl0 := by
  intro c hc
  refine ⟨Aof (tabT.getD c []), fun d hd hdc => (naeL_iff _ _ _).2 ?_⟩
  have key : ∀ c, c < 7 → ∀ d, d < 7 → d ≠ c → naeM (Cl0.getD d []) (Aof (tabT.getD c [])) := by
    decide +kernel
  exact key c hc d hd hdc

def z0B (F : List (List ℕ)) : Bool := decide (z0P F)

theorem z0_pairsB : ∀ u, u < 6 → ∀ v, v < 6 → u ≠ v →
    z0B (mg u v 0 Cl0) = true ∨ z0B (mg u v 1 Cl0) = true := by
  decide +kernel

theorem z0_pairs : ∀ u, u < 6 → ∀ v, v < 6 → u ≠ v → z0P (mg u v 0 Cl0) ∨ z0P (mg u v 1 Cl0) := by
  intro u hu v hv huv
  rcases z0_pairsB u hu v hv huv with k | k
  · exact Or.inl (of_decide_eq_true k)
  · exact Or.inr (of_decide_eq_true k)

def cutC (w : ℕ) (C : List ℕ) : List ℕ := C.map (fun l => if l / 2 = w then 12 + l % 2 else l)

abbrev condP (w : ℕ) (t : List Bool) : Prop :=
  (∃ c, c < 7 ∧ t.getD c false = true ∧ w ∈ (Cl0.getD c []).map (· / 2)) ∧
  (∃ c, c < 7 ∧ t.getD c false = false ∧ w ∈ (Cl0.getD c []).map (· / 2))

abbrev cutP (w : ℕ) (t : List Bool) : Prop := ∃ L ∈ allBL 7, ∀ c, c < 7 →
    naeM (if t.getD c false = true then cutC w (Cl0.getD c []) else Cl0.getD c []) (Aof L)

def condB (w : ℕ) (t : List Bool) : Bool := decide (condP w t)

def cutB (w : ℕ) (t : List Bool) : Bool := decide (cutP w t)

theorem cut_checkB : ∀ w, w < 6 → ∀ t ∈ allBL 7, condB w t = true → cutB w t = true := by
  decide +kernel

theorem cut_check : ∀ w, w < 6 → ∀ t ∈ allBL 7, condP w t → cutP w t := fun w hw t ht hc =>
  of_decide_eq_true (cut_checkB w hw t ht (decide_eq_true hc))

theorem no_cut (Cp : List (List ℕ)) (g : ℕ → ℕ) (hcut : cutting Cp Cl0 g) (hsq : sq Cp) :
    ¬ bad Cp := by
  obtain ⟨hlen, hmap⟩ := hcut
  have hlen7 : Cp.length = 7 := by rw [hlen]; rfl
  have hmap' : ∀ c, c < 7 → (Cp.getD c []).map (rn g) = Cl0.getD c [] := fun c hc =>
    hmap c (by omega)
  obtain ⟨-, hsq2⟩ := hsq
  rw [hlen7] at hsq2

  have inj : ∀ c, c < 7 → ∀ l ∈ Cp.getD c [], ∀ l' ∈ Cp.getD c [], g (l / 2) = g (l' / 2) → l = l' := by
    intro c hc l hl l' hl' he
    have nd := cl_nodup c hc
    rw [← hmap' c hc, List.map_map] at nd
    exact List.inj_on_of_nodup_map nd hl hl' (by simp only [Function.comp, rn_div]; exact he)
  have gmaps : ∀ x, x < 7 → g x < 6 := by
    intro x hx
    obtain ⟨c, hc, p, hp, hpx⟩ := hsq2 x hx
    have hmem : rn g ((Cp.getD c []).getD p 0) ∈ Cl0.getD c [] := by
      rw [← hmap' c hc]; exact List.mem_map_of_mem (getD_mem hp)
    have h12 := cl_lt c hc _ hmem
    have := rn_div g ((Cp.getD c []).getD p 0)
    rw [hpx] at this
    omega
  obtain ⟨a, ha, b, hb, hab, hgab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range 7) (t := Finset.range 6) (f := g) (by simp)
    (fun x hx => by simp only [Finset.coe_range, Set.mem_Iio] at hx ⊢; exact gmaps x hx)
  simp only [Finset.mem_range] at ha hb
  let φ : ℕ → ℕ := fun x => if x = b then 6 else g x
  let t : List Bool := (List.range 7).map (fun c => decide (∃ l ∈ Cp.getD c [], l / 2 = b))
  have ht : ∀ c, c < 7 → (t.getD c false = true ↔ ∃ l ∈ Cp.getD c [], l / 2 = b) := by
    intro c hc
    simp only [t, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
    simp
  have hD : ∀ c, c < 7 → (Cp.getD c []).map (rn φ) =
      if t.getD c false = true then cutC (g b) (Cl0.getD c []) else Cl0.getD c [] := by
    intro c hc
    rw [← hmap' c hc]
    split_ifs with hex
    · obtain ⟨l0, hl0, hl0b⟩ := (ht c hc).1 hex
      unfold cutC
      rw [List.map_map]
      apply List.map_congr_left
      intro l hl
      simp only [Function.comp, rn_div, rn_mod]
      by_cases hlb : l / 2 = b
      · simp only [φ, rn, hlb, ↓reduceIte]
      · have hne : g (l / 2) ≠ g b := by
          intro he
          have := inj c hc l hl l0 hl0 (by rw [hl0b]; exact he)
          subst this; exact hlb hl0b
        simp only [φ, rn, hlb, hne, ↓reduceIte]
    · apply List.map_congr_left
      intro l hl
      have hlb : l / 2 ≠ b := fun h => hex ((ht c hc).2 ⟨l, hl, h⟩)
      simp only [φ, rn, hlb, ↓reduceIte]
  have hcond : condP (g b) t := by
    constructor
    · obtain ⟨c, hc, p, hp, hpb⟩ := hsq2 b hb
      refine ⟨c, hc, (ht c hc).2 ⟨_, getD_mem hp, hpb⟩, ?_⟩
      rw [← hmap' c hc, List.map_map]
      exact List.mem_map.2 ⟨_, getD_mem hp, by simp only [Function.comp, rn_div, hpb]⟩
    · obtain ⟨c, hc, p, hp, hpa⟩ := hsq2 a ha
      refine ⟨c, hc, ?_, ?_⟩
      · cases htc : t.getD c false
        · rfl
        · obtain ⟨l', hl', hl'b⟩ := (ht c hc).1 htc
          have := inj c hc _ (getD_mem hp) l' hl' (by rw [hpa, hl'b, hgab])
          rw [← this, hpa] at hl'b
          exact absurd hl'b hab
      · rw [← hmap' c hc, List.map_map]
        exact List.mem_map.2 ⟨_, getD_mem hp, by simp only [Function.comp, rn_div, hpa, hgab]⟩
  obtain ⟨L, -, hL⟩ := cut_check (g b) (gmaps b hb) t (mem_allBL _ _ (by simp [t])) hcond
  intro hbad
  apply hbad
  refine ⟨fun x => Aof L (φ x), fun c hc => ?_⟩
  rw [hlen7] at hc
  rw [naeL_iff, ← naeM_map, hD c hc]
  exact hL c hc

theorem mg_big (u v : ℕ) (hv : 6 ≤ v) : mg u v 0 Cl0 = Cl0 := by
  unfold mg
  conv_rhs => rw [← List.map_id Cl0]
  apply List.map_congr_left
  intro C hC
  conv_rhs => rw [← List.map_id C]
  apply List.map_congr_left
  intro l hl
  have := cl_all C hC l hl
  have hne : ¬ l / 2 = v := by omega
  simp only [hne, ↓reduceIte, id]

theorem mg_swap (u v : ℕ) (hu : 6 ≤ u) :
    (mg u v 0 Cl0).map (List.map (rn (Equiv.swap u v))) = Cl0 := by
  unfold mg
  rw [List.map_map]
  conv_rhs => rw [← List.map_id Cl0]
  apply List.map_congr_left
  intro C hC
  simp only [Function.comp, List.map_map]
  conv_rhs => rw [← List.map_id C]
  apply List.map_congr_left
  intro l hl
  have := cl_all C hC l hl
  simp only [Function.comp, id]
  by_cases hlv : l / 2 = v
  · simp only [hlv, ↓reduceIte]
    unfold rn
    have e1 : (2 * u + (l % 2 + 0) % 2) / 2 = u := by omega
    rw [e1, Equiv.swap_apply_left]
    omega
  · simp only [hlv, ↓reduceIte]
    unfold rn
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) hlv]
    omega

theorem no_z0 : ¬ ∃ u v : ℕ, u ≠ v ∧ z0 (mg u v 0 Cl0) ∧ z0 (mg u v 1 Cl0) := by
  rintro ⟨u, v, huv, h0, h1⟩
  by_cases hv : v < 6
  · by_cases hu : u < 6
    · rcases z0_pairs u hu v hv huv with k | k
      · exact not_z0 _ (by simp [mg, Cl0]) k h0
      · exact not_z0 _ (by simp [mg, Cl0]) k h1
    · have := z0_rename _ _ (Equiv.injective (Equiv.swap u v)) h0
      rw [mg_swap u v (by omega)] at this
      exact not_z0 Cl0 rfl z0P_Cl this
  · rw [mg_big u v (by omega)] at h0
    exact not_z0 Cl0 rfl z0P_Cl h0

end PEqualNP.Outside.L_lib_26121_aux

open PEqualNP.Outside.L_lib_26121_aux in
theorem PEqualNP.Outside.L_lib_26121 : (
  ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
      S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
    let z0 : List (List ℕ) → Prop := fun F =>
      ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
        ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
    let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
      F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
    n ≤ 7 →
    (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
    (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
    bad Cl → minl Cl → Cl.length = n + 1 →
    ((∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) ∨
     (∃ u v : ℕ, u ≠ v ∧ z0 (mg u v 0 Cl) ∧ z0 (mg u v 1 Cl))))
  ) := by
  intro h
  rcases h Cl0 6 (by decide) shapeCl covCl badCl minlCl rfl with ⟨Cp, g, hc, hs, hb⟩ | hz
  · exact no_cut Cp g hc hs hb
  · exact no_z0 hz
