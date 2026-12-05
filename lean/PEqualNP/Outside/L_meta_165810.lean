import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165810

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.not, [4]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [5, 9]⟩,
   ⟨.and, [1, 10]⟩,
   ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165810

theorem PEqualNP.Outside.L_meta_165810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348816030400511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165810.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165810.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
