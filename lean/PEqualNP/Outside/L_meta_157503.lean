import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
   ⟨.and, [1, 3]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.not, [6]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157503

theorem PEqualNP.Outside.L_meta_157503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248923529298522999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157503.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157503.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
