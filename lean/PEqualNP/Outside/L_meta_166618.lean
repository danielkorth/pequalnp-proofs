import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166618

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.or, [6, 9]⟩,
   ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166618

theorem PEqualNP.Outside.L_meta_166618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152651025014786560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166618.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166618.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
