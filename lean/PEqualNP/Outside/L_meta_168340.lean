import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168340

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.or, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_168340

theorem PEqualNP.Outside.L_meta_168340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520853841575765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168340.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168340.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
