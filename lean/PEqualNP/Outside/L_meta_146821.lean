import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146821

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146821

theorem PEqualNP.Outside.L_meta_146821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421723318668480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146821.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146821.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
