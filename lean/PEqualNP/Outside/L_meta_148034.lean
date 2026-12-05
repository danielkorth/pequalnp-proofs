import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148034

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.and, [2, 7]⟩,
   ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_148034

theorem PEqualNP.Outside.L_meta_148034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430889876782975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_148034.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148034.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
