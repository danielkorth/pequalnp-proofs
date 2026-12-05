import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24722_aux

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

lemma getD_adj {n m i j : ℕ} (hi : i < n) (hj : j < n) :
    ((List.range (n * n)).map (fun i => adj m (i / n) (i % n))).getD (i * n + j) false
      = adj m i j := by
  have hlt : i * n + j < n * n := by nlinarith
  have hn : 0 < n := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  have h1 : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [h1, h2]

end PEqualNP.Outside.L_lib_24722_aux

open PEqualNP.Outside.L_lib_24722_aux in
theorem PEqualNP.Outside.L_lib_24722 : (
  ∀ n m : ℕ, 1 ≤ n →
    ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ↔ PEqualNP.UniformTemplate.threeCol n m = true)
  ) := by
  intro n m hn
  constructor
  · rintro ⟨n', hlen, c, hc⟩
    simp only [List.length_map, List.length_range] at hlen
    have hn' : n' = n := (Nat.mul_self_inj.mp hlen.symm)
    subst hn'
    refine encode_col (fun u => (c u).val) (fun u _ => (c u).isLt) ?_
    intro u hu v hv ha heq
    exact hc u v hu hv (by rw [getD_adj hu hv]; exact ha) (Fin.ext heq)
  · intro h
    obtain ⟨col, hc3, hcp⟩ := decode_col h
    refine ⟨n, by simp, fun u => ⟨col u % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    intro i j hi hj hw heq
    rw [getD_adj hi hj] at hw
    have := congrArg Fin.val heq
    simp only at this
    rw [Nat.mod_eq_of_lt (hc3 i hi), Nat.mod_eq_of_lt (hc3 j hj)] at this
    exact hcp i hi j hj hw this
