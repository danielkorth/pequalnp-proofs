import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169719

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.not, [3]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.not, [10]⟩,
   ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169719

theorem PEqualNP.Outside.L_meta_169719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407336975661268787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169719.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169719.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
