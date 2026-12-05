import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151097

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151097

theorem PEqualNP.Outside.L_meta_151097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489181603041116160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151097.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151097.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
