import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154009

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.or, [7, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_154009

theorem PEqualNP.Outside.L_meta_154009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216886441685986047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154009.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154009.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
