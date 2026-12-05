import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167333

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [3, 9]⟩,
   ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167333

theorem PEqualNP.Outside.L_meta_167333 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521883191541760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167333.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167333.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
