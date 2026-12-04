import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146685

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [4, 9]⟩,
   ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146685

theorem PEqualNP.Outside.L_meta_146685 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071562002432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146685.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146685.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
