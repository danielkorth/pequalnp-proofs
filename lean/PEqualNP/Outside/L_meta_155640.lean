import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155640

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [6, 10]⟩,
   ⟨.or, [6, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_155640

theorem PEqualNP.Outside.L_meta_155640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148952220660760447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_155640.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155640.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
