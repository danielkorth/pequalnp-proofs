import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160109

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
   ⟨.or, [1, 6]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.and, [1, 2]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_160109

theorem PEqualNP.Outside.L_meta_160109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216146526906925248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160109.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160109.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
