import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132128

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.and, [1, 3]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [4, 9]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.or, [12, 13]⟩,
   ⟨.not, [14]⟩,
   ⟨.or, [8, 11]⟩,
   ⟨.and, [10, 16]⟩,
   ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132128

theorem PEqualNP.Outside.L_meta_132128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226143634707731729 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_132128.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_132128.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
