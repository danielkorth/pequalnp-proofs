import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149158

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149158

theorem PEqualNP.Outside.L_meta_149158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376636274999312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149158.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149158.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
