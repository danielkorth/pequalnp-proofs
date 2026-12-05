import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157464

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.not, [1]⟩,
   ⟨.not, [5]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.or, [9, 10]⟩,
   ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_157464

theorem PEqualNP.Outside.L_meta_157464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4290493371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157464.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157464.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
