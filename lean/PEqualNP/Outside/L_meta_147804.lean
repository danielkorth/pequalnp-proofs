import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147804

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [2, 8]⟩,
   ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147804

theorem PEqualNP.Outside.L_meta_147804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456845040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147804.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147804.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
