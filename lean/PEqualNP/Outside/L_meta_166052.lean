import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166052

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166052

theorem PEqualNP.Outside.L_meta_166052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027805171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166052.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166052.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
