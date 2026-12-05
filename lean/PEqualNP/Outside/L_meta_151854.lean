import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151854

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.and, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151854

theorem PEqualNP.Outside.L_meta_151854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978648795805122560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151854.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151854.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
