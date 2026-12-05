import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148405

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.not, [0]⟩,
   ⟨.and, [4, 9]⟩,
   ⟨.or, [6, 10]⟩,
   ⟨.not, [11]⟩], 13⟩

end PEqualNP.Outside.L_meta_148405

theorem PEqualNP.Outside.L_meta_148405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6727814890474831871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148405.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148405.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
