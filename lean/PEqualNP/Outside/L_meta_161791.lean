import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161791

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_161791

theorem PEqualNP.Outside.L_meta_161791 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216360655511932108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_161791.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_161791.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
