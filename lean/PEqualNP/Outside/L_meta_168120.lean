import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168120

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168120

theorem PEqualNP.Outside.L_meta_168120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297905545128116223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168120.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168120.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
