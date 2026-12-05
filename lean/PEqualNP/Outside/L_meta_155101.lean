import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155101

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155101

theorem PEqualNP.Outside.L_meta_155101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038439444479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_155101.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155101.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
