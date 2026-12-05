import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24726_aux

open PEqualNP.UniformTemplate

lemma encode_col {n m : ℕ} (col : ℕ → ℕ) (hcol : ∀ u < n, col u < 3)
    (hproper : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  let ds := (List.range n).map col
  have hds : ∀ d ∈ ds, d < 3 := by
    intro d hd
    rcases List.mem_map.mp (show d ∈ (List.range n).map col from hd) with ⟨u, hu, rfl⟩
    exact hcol u (List.mem_range.mp hu)
  have hc : Nat.ofDigits 3 ds < 3 ^ n := by
    simpa only [ds, List.length_map, List.length_range] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < (3 : ℕ)) hds
  have hdig (u : ℕ) (hu : u < n) : dig 3 (Nat.ofDigits 3 ds) (u + 1) = col u := by
    have hidx : u < ds.length := by
      simpa only [ds, List.length_map, List.length_range] using hu
    have hh : (ds.drop u).head! = col u := by
      apply List.head!_of_head?
      rw [List.head?_drop, List.getElem?_eq_getElem hidx]
      simp only [ds, List.getElem_map, List.getElem_range]
    rw [dig, Nat.add_sub_cancel,
      Nat.ofDigits_div_pow_eq_ofDigits_drop u (by decide) ds hds,
      Nat.ofDigits_mod_eq_head!, hh, Nat.mod_eq_of_lt (hcol u hu)]
  unfold threeCol
  refine List.any_eq_true.mpr ⟨Nat.ofDigits 3 ds, List.mem_range.mpr hc, ?_⟩
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  cases he : adj m u v with
  | false => simp
  | true =>
    have hne : (col u == col v) = false := beq_eq_false_iff_ne.mpr (hproper u hu' v hv' he)
    simp [hdig u hu', hdig v hv', hne]

lemma decode_col {n m : ℕ} (h : threeCol n m = true) :
    ∃ col : ℕ → ℕ, (∀ u < n, col u < 3) ∧
      ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v := by
  unfold threeCol at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  refine ⟨fun u => dig 3 c (u + 1), fun u _ => Nat.mod_lt _ (by norm_num), ?_⟩
  intro u hu v hv ha heq
  have h1 := List.all_eq_true.mp hc u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
  simp [ha, heq] at h2

def lit (b : Bool) : ℕ := if b then 1 else 2

def aCol (X NY Z : ℕ) : ℕ := if X = NY then (if NY = Z then 0 else 3 - X) else 0

def bCol (X NY Z : ℕ) : ℕ := if X = NY then (if NY = Z then 3 - NY else 0) else 3 - NY

lemma clause_ok (a b c : Bool) (h : ¬(a = b ∧ b = c)) :
    aCol (lit a) (3 - lit b) (lit c) ≠ bCol (lit a) (3 - lit b) (lit c) ∧
    aCol (lit a) (3 - lit b) (lit c) ≠ lit a ∧
    aCol (lit a) (3 - lit b) (lit c) ≠ 3 - lit b ∧
    bCol (lit a) (3 - lit b) (lit c) ≠ 3 - lit b ∧
    bCol (lit a) (3 - lit b) (lit c) ≠ lit c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

def col (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (s : ℕ → Bool) (v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ 2 * nv then
    (if v % 2 = 1 then lit (s ((v - 1) / 2)) else 3 - lit (s ((v - 1) / 2)))
  else
    let t := cl.getD ((v - 1 - 2 * nv) / 2) (0, 0, 0)
    if (v - 1 - 2 * nv) % 2 = 0 then aCol (lit (s t.1)) (3 - lit (s t.2.1)) (lit (s t.2.2))
    else bCol (lit (s t.1)) (3 - lit (s t.2.1)) (lit (s t.2.2))

lemma lit_cases (b : Bool) : lit b = 1 ∨ lit b = 2 := by cases b <;> simp [lit]

lemma col_lt (nv cl s v) : col nv cl s v < 3 := by
  unfold col aCol bCol
  rcases lit_cases (s ((v - 1) / 2)) with h | h <;>
  rcases lit_cases (s (cl.getD ((v - 1 - 2 * nv) / 2) (0, 0, 0)).1) with h1 | h1 <;>
  rcases lit_cases (s (cl.getD ((v - 1 - 2 * nv) / 2) (0, 0, 0)).2.1) with h2 | h2 <;>
  rcases lit_cases (s (cl.getD ((v - 1 - 2 * nv) / 2) (0, 0, 0)).2.2) with h3 | h3 <;>
  simp only [h, h1, h2, h3] <;> split_ifs <;> omega

lemma col_zero (nv cl s) : col nv cl s 0 = 0 := by simp [col]

lemma col_lit (nv cl s v) (h1 : 1 ≤ v) (h2 : v ≤ 2 * nv) : col nv cl s v ≠ 0 := by
  unfold col
  rcases lit_cases (s ((v - 1) / 2)) with h | h <;> simp only [h] <;> split_ifs <;> omega

lemma col_pos (nv cl s i) (hi : i < nv) : col nv cl s (1 + 2 * i) = lit (s i) := by
  have e1 : (1 + 2 * i - 1) / 2 = i := by omega
  have e2 : (1 + 2 * i) % 2 = 1 := by omega
  unfold col
  rw [if_neg (by omega), if_pos (by omega), if_pos e2, e1]

lemma col_neg (nv cl s i) (hi : i < nv) : col nv cl s (2 + 2 * i) = 3 - lit (s i) := by
  have e1 : (2 + 2 * i - 1) / 2 = i := by omega
  have e2 : (2 + 2 * i) % 2 = 0 := by omega
  unfold col
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), e1]

lemma col_a (nv cl s j) (t : ℕ × ℕ × ℕ) (ht : cl[j]? = some t) :
    col nv cl s (1 + 2 * nv + 2 * j) = aCol (lit (s t.1)) (3 - lit (s t.2.1)) (lit (s t.2.2)) := by
  have e1 : (1 + 2 * nv + 2 * j - 1 - 2 * nv) / 2 = j := by omega
  have e2 : (1 + 2 * nv + 2 * j - 1 - 2 * nv) % 2 = 0 := by omega
  have e3 : cl.getD j (0, 0, 0) = t := by simp [List.getD_eq_getElem?_getD, ht]
  simp only [col, e1, e2, e3]
  split_ifs <;> first | rfl | contradiction | omega

lemma col_b (nv cl s j) (t : ℕ × ℕ × ℕ) (ht : cl[j]? = some t) :
    col nv cl s (2 + 2 * nv + 2 * j) = bCol (lit (s t.1)) (3 - lit (s t.2.1)) (lit (s t.2.2)) := by
  have e1 : (2 + 2 * nv + 2 * j - 1 - 2 * nv) / 2 = j := by omega
  have e2 : (2 + 2 * nv + 2 * j - 1 - 2 * nv) % 2 = 1 := by omega
  have e3 : cl.getD j (0, 0, 0) = t := by simp [List.getD_eq_getElem?_getD, ht]
  simp only [col, e1, e2, e3]
  split_ifs <;> first | rfl | contradiction | omega

end PEqualNP.Outside.L_lib_24726_aux

open PEqualNP.Outside.L_lib_24726_aux in
theorem PEqualNP.Outside.L_lib_24726 : (
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < nv ∧ t.2.1 < nv ∧ t.2.2 < nv) →
    let n : ℕ := 1 + 2 * nv + 2 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u = 0 ∧ 1 ≤ v ∧ v ≤ 2 * nv) ∨
      (∃ i : ℕ, i < nv ∧ u = 1 + 2 * i ∧ v = 2 + 2 * i) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = 1 + 2 * nv + 2 * j ∧ v = 2 + 2 * nv + 2 * j) ∨
         (v = 1 + 2 * nv + 2 * j ∧ (u = 1 + 2 * t.1 ∨ u = 2 + 2 * t.2.1)) ∨
         (v = 2 + 2 * nv + 2 * j ∧ (u = 2 + 2 * t.2.1 ∨ u = 1 + 2 * t.2.2))));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    (PEqualNP.UniformTemplate.threeCol n m = true ↔
      ∃ s : ℕ → Bool, ∀ t ∈ cl, ¬ (s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2))
  ) := by
  intro nv cl m hcl
  dsimp only
  intro hadj
  have hjlt : ∀ j t, cl[j]? = some t → j < cl.length ∧ t ∈ cl := by
    intro j t h
    exact ⟨(List.getElem?_eq_some_iff.mp h).1, List.mem_of_getElem? h⟩
  constructor
  · intro h
    obtain ⟨c, hc3, hcp⟩ := decode_col h
    refine ⟨fun i => decide (c (1 + 2 * i) < c (2 + 2 * i)), ?_⟩
    intro t ht
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨hjl, -⟩ := hjlt j t hj
    obtain ⟨hx, hy, hz⟩ := hcl t ht

    have E := fun u v hu hv (he : _) => hcp u hu v hv ((hadj u v hu hv).mpr (Or.inl he))
    have h0x := E 0 (1 + 2 * t.1) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have h0py := E 0 (1 + 2 * t.2.1) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have h0ny := E 0 (2 + 2 * t.2.1) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have h0z := E 0 (1 + 2 * t.2.2) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have h0nx := E 0 (2 + 2 * t.1) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have h0nz := E 0 (2 + 2 * t.2.2) (by omega) (by omega) (Or.inl ⟨rfl, by omega, by omega⟩)
    have hxx := E (1 + 2 * t.1) (2 + 2 * t.1) (by omega) (by omega)
      (Or.inr (Or.inl ⟨t.1, hx, rfl, rfl⟩))
    have hyy := E (1 + 2 * t.2.1) (2 + 2 * t.2.1) (by omega) (by omega)
      (Or.inr (Or.inl ⟨t.2.1, hy, rfl, rfl⟩))
    have hzz := E (1 + 2 * t.2.2) (2 + 2 * t.2.2) (by omega) (by omega)
      (Or.inr (Or.inl ⟨t.2.2, hz, rfl, rfl⟩))
    have hab := E (1 + 2 * nv + 2 * j) (2 + 2 * nv + 2 * j) (by omega) (by omega)
      (Or.inr (Or.inr ⟨j, t, hj, Or.inl ⟨rfl, rfl⟩⟩))
    have hxa := E (1 + 2 * t.1) (1 + 2 * nv + 2 * j) (by omega) (by omega)
      (Or.inr (Or.inr ⟨j, t, hj, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))
    have hya := E (2 + 2 * t.2.1) (1 + 2 * nv + 2 * j) (by omega) (by omega)
      (Or.inr (Or.inr ⟨j, t, hj, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩))
    have hyb := E (2 + 2 * t.2.1) (2 + 2 * nv + 2 * j) (by omega) (by omega)
      (Or.inr (Or.inr ⟨j, t, hj, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩))
    have hzb := E (1 + 2 * t.2.2) (2 + 2 * nv + 2 * j) (by omega) (by omega)
      (Or.inr (Or.inr ⟨j, t, hj, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩))
    have b0 := hc3 0 (by omega)
    have b1 := hc3 (1 + 2 * t.1) (by omega)
    have b2 := hc3 (2 + 2 * t.1) (by omega)
    have b3 := hc3 (1 + 2 * t.2.1) (by omega)
    have b4 := hc3 (2 + 2 * t.2.1) (by omega)
    have b5 := hc3 (1 + 2 * t.2.2) (by omega)
    have b6 := hc3 (2 + 2 * t.2.2) (by omega)
    have b7 := hc3 (1 + 2 * nv + 2 * j) (by omega)
    have b8 := hc3 (2 + 2 * nv + 2 * j) (by omega)
    simp only [decide_eq_decide]
    omega
  · rintro ⟨s, hs⟩
    apply encode_col (col nv cl s) (fun u _ => col_lt nv cl s u)
    have key : ∀ u v, (u = 0 ∧ 1 ≤ v ∧ v ≤ 2 * nv) ∨
      (∃ i : ℕ, i < nv ∧ u = 1 + 2 * i ∧ v = 2 + 2 * i) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = 1 + 2 * nv + 2 * j ∧ v = 2 + 2 * nv + 2 * j) ∨
         (v = 1 + 2 * nv + 2 * j ∧ (u = 1 + 2 * t.1 ∨ u = 2 + 2 * t.2.1)) ∨
         (v = 2 + 2 * nv + 2 * j ∧ (u = 2 + 2 * t.2.1 ∨ u = 1 + 2 * t.2.2)))) →
        col nv cl s u ≠ col nv cl s v := by
      rintro u v (⟨rfl, h1, h2⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, t, hj, H⟩)
      · rw [col_zero]; exact (col_lit nv cl s v h1 h2).symm
      · rw [col_pos nv cl s i hi, col_neg nv cl s i hi]
        rcases lit_cases (s i) with h | h <;> omega
      · obtain ⟨-, ht⟩ := hjlt j t hj
        obtain ⟨hx, hy, hz⟩ := hcl t ht
        obtain ⟨k1, k2, k3, k4, k5⟩ := clause_ok (s t.1) (s t.2.1) (s t.2.2) (hs t ht)
        rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · rw [col_a nv cl s j t hj, col_b nv cl s j t hj]; exact k1
        · rw [col_a nv cl s j t hj, col_pos nv cl s _ hx]; exact k2.symm
        · rw [col_a nv cl s j t hj, col_neg nv cl s _ hy]; exact k3.symm
        · rw [col_b nv cl s j t hj, col_neg nv cl s _ hy]; exact k4.symm
        · rw [col_b nv cl s j t hj, col_pos nv cl s _ hz]; exact k5.symm
    intro u hu v hv ha
    rcases (hadj u v hu hv).mp ha with h | h
    · exact key u v h
    · exact (key v u h).symm
