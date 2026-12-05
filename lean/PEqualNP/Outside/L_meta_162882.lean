import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162882

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_162882

theorem PEqualNP.Outside.L_meta_162882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_162882.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_162882.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
