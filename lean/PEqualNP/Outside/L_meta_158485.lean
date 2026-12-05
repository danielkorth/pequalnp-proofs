import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158485

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158485

theorem PEqualNP.Outside.L_meta_158485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382557249450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158485.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158485.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
