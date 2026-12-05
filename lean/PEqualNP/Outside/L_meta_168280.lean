import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168280

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.not, [3]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.or, [2, 10]⟩,
   ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168280

theorem PEqualNP.Outside.L_meta_168280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086169125763991756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168280.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168280.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
