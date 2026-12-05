import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156435

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_156435

theorem PEqualNP.Outside.L_meta_156435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084772776903312645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156435.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156435.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
