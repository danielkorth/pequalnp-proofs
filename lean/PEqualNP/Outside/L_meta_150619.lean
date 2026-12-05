import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150619

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [1, 9]⟩,
   ⟨.or, [9, 10]⟩,
   ⟨.not, [10]⟩], 12⟩

end PEqualNP.Outside.L_meta_150619

theorem PEqualNP.Outside.L_meta_150619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764762649363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150619.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150619.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
