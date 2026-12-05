import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166411

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.and, [8, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_166411

theorem PEqualNP.Outside.L_meta_166411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361770404005889092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166411.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166411.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
