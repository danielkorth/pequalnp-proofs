import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142392

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.and, [1, 4]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142392

theorem PEqualNP.Outside.L_meta_142392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986953020669497617 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142392.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142392.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
