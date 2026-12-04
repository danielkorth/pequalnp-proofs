import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143679

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.and, [2, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143679

theorem PEqualNP.Outside.L_meta_143679 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715729166528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143679.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143679.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
