import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151447

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [7, 9]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.or, [6, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_151447

theorem PEqualNP.Outside.L_meta_151447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723550950945008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151447.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151447.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
