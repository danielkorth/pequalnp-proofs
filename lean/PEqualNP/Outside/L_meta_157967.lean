import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157967

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [2, 4]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_157967

theorem PEqualNP.Outside.L_meta_157967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635843927052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157967.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157967.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
