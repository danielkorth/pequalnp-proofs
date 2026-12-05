import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151008

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.not, [3]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151008

theorem PEqualNP.Outside.L_meta_151008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328295959240752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151008.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151008.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
