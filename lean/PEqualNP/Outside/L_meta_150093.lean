import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150093

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
   ⟨.or, [1, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.or, [0, 9]⟩,
   ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150093

theorem PEqualNP.Outside.L_meta_150093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250131057322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150093.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150093.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
