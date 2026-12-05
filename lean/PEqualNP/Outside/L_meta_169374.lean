import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169374

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [0, 10]⟩,
   ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169374

theorem PEqualNP.Outside.L_meta_169374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216954512386875616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169374.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169374.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
