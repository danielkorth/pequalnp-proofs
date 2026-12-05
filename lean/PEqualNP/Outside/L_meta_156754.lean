import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156754

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.or, [5, 9]⟩,
   ⟨.and, [3, 10]⟩,
   ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156754

theorem PEqualNP.Outside.L_meta_156754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969068787240448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156754.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156754.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
