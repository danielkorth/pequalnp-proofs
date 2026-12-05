import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151225

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.or, [2, 10]⟩,
   ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151225

theorem PEqualNP.Outside.L_meta_151225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383904690170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151225.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151225.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
