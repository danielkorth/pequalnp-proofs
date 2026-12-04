import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146758

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146758

theorem PEqualNP.Outside.L_meta_146758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158508199932590847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146758.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146758.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
