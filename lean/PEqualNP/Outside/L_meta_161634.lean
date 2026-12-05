import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [7, 9]⟩,
   ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_161634

theorem PEqualNP.Outside.L_meta_161634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027755810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_161634.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_161634.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
