import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147816

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [1, 8]⟩,
   ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147816

theorem PEqualNP.Outside.L_meta_147816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750701876891647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147816.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147816.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
