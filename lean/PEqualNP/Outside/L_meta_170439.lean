import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170439

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.and, [8, 10]⟩,
   ⟨.or, [2, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170439

theorem PEqualNP.Outside.L_meta_170439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032171453217520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170439.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170439.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
