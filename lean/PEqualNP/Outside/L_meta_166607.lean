import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166607

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.and, [1, 3]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166607

theorem PEqualNP.Outside.L_meta_166607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158786380468121600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166607.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166607.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
