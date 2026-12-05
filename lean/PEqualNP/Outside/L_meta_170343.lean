import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170343

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_170343

theorem PEqualNP.Outside.L_meta_170343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782937960976657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170343.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170343.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
