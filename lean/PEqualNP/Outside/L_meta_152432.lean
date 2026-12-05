import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152432

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.and, [2, 9]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_152432

theorem PEqualNP.Outside.L_meta_152432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209249680042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152432.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152432.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
