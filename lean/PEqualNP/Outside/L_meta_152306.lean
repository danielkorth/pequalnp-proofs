import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152306

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152306

theorem PEqualNP.Outside.L_meta_152306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069413470190 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152306.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152306.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
