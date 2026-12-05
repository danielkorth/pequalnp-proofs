import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156194

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156194

theorem PEqualNP.Outside.L_meta_156194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462534307348464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156194.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156194.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
