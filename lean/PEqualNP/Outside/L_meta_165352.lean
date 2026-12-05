import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165352

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165352

theorem PEqualNP.Outside.L_meta_165352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854581349056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165352.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165352.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
