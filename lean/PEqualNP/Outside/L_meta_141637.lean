import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141637

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141637

theorem PEqualNP.Outside.L_meta_141637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764173248856064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141637.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141637.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
