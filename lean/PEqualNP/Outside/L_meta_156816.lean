import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156816

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.not, [5]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [5, 9]⟩,
   ⟨.or, [8, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_156816

theorem PEqualNP.Outside.L_meta_156816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070969246019485695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156816.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156816.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
