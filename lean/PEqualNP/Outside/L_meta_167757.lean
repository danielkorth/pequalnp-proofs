import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167757

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.not, [2]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.and, [5, 10]⟩,
   ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_167757

theorem PEqualNP.Outside.L_meta_167757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085364194481598704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167757.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167757.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
