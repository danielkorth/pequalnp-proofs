import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171198

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
   ⟨.not, [3]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [1, 10]⟩,
   ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171198

theorem PEqualNP.Outside.L_meta_171198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577817561834255296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171198.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171198.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
