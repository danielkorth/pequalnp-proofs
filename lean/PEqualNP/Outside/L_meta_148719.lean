import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148719

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.or, [2, 9]⟩,
   ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148719

theorem PEqualNP.Outside.L_meta_148719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4272619178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148719.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148719.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
