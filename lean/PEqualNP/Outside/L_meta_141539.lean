import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141539

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.and, [3, 8]⟩,
   ⟨.or, [6, 9]⟩,
   ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_141539

theorem PEqualNP.Outside.L_meta_141539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413242538526769152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141539.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141539.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
