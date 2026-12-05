import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165479

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.not, [0]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.not, [3]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165479

theorem PEqualNP.Outside.L_meta_165479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5548237925335911679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165479.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165479.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
