import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162922

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.not, [10]⟩,
   ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_162922

theorem PEqualNP.Outside.L_meta_162922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871890383196127231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_162922.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_162922.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
