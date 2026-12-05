import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158385

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [7, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_158385

theorem PEqualNP.Outside.L_meta_158385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009200827120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158385.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158385.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
