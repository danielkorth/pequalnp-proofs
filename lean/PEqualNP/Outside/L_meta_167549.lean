import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167549

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [2, 9]⟩,
   ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167549

theorem PEqualNP.Outside.L_meta_167549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592572260351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167549.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167549.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
