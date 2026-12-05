import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165477

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.and, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_165477

theorem PEqualNP.Outside.L_meta_165477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578712554407723008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165477.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165477.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
