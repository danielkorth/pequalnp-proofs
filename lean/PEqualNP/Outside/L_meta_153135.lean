import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153135

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.not, [0]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [4, 9]⟩,
   ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153135

theorem PEqualNP.Outside.L_meta_153135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446475792872374272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_153135.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153135.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
