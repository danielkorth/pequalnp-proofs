import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146690

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [1, 2]⟩,
   ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146690

theorem PEqualNP.Outside.L_meta_146690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740504591727808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146690.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146690.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
