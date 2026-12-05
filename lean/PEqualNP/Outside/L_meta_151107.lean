import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151107

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.not, [5]⟩,
   ⟨.or, [1, 6]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151107

theorem PEqualNP.Outside.L_meta_151107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866648793087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151107.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151107.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
