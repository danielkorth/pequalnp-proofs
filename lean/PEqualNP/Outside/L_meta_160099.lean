import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160099

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
   ⟨.not, [2]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.or, [0, 9]⟩,
   ⟨.not, [5]⟩,
   ⟨.or, [8, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_160099

theorem PEqualNP.Outside.L_meta_160099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048727204704175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160099.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160099.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
