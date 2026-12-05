import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157690

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.and, [3, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_157690

theorem PEqualNP.Outside.L_meta_157690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374702975198167040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157690.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157690.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
