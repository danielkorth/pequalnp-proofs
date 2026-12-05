import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156777

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.not, [4]⟩,
   ⟨.and, [9, 10]⟩,
   ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156777

theorem PEqualNP.Outside.L_meta_156777 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456906492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156777.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156777.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
