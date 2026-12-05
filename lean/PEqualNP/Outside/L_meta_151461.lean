import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151461

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.not, [5]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151461

theorem PEqualNP.Outside.L_meta_151461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293499005873643359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151461.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151461.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
