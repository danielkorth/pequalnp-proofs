import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161050

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [0, 9]⟩,
   ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_161050

theorem PEqualNP.Outside.L_meta_161050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299049105940742143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_161050.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_161050.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
