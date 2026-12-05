import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155516

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.or, [2, 10]⟩,
   ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155516

theorem PEqualNP.Outside.L_meta_155516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602943531530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_155516.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155516.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
