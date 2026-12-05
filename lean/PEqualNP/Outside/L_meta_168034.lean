import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168034

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.not, [0]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.or, [6, 9]⟩,
   ⟨.and, [4, 10]⟩,
   ⟨.or, [1, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168034

theorem PEqualNP.Outside.L_meta_168034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837570296302796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168034.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168034.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
