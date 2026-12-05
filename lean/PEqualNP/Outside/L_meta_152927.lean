import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152927

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [1, 3]⟩,
   ⟨.not, [8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [2, 11]⟩,
   ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152927

theorem PEqualNP.Outside.L_meta_152927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364403428578214122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152927.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152927.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
