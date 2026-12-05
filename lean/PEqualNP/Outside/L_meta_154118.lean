import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154118

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.and, [2, 10]⟩,
   ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154118

theorem PEqualNP.Outside.L_meta_154118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442518379934837888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154118.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154118.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
