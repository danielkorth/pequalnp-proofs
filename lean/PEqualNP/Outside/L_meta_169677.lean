import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169677

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.not, [10]⟩,
   ⟨.or, [4, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169677

theorem PEqualNP.Outside.L_meta_169677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567464654296919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169677.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169677.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
