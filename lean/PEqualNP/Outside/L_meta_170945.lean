import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170945

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [6, 9]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.not, [10]⟩], 12⟩

end PEqualNP.Outside.L_meta_170945

theorem PEqualNP.Outside.L_meta_170945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217024933942726415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170945.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170945.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
