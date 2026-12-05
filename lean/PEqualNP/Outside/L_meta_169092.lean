import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169092

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.not, [5]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169092

theorem PEqualNP.Outside.L_meta_169092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442319873414791168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169092.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169092.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
