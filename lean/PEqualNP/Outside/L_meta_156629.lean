import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156629

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [1, 9]⟩,
   ⟨.not, [2]⟩,
   ⟨.or, [6, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_156629

theorem PEqualNP.Outside.L_meta_156629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12634197112206503765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156629.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156629.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
