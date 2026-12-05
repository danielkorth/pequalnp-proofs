import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164733

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [5, 9]⟩,
   ⟨.or, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164733

theorem PEqualNP.Outside.L_meta_164733 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762199098283838668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164733.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164733.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
