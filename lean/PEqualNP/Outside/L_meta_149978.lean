import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149978

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.and, [1, 5]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149978

theorem PEqualNP.Outside.L_meta_149978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699889921225654272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149978.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149978.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
