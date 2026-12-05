import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168122

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [6, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_168122

theorem PEqualNP.Outside.L_meta_168122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425643159040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168122.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168122.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
