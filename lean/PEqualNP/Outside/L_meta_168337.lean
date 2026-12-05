import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168337

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.and, [2, 9]⟩,
   ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168337

theorem PEqualNP.Outside.L_meta_168337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9291067320672747648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168337.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168337.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
