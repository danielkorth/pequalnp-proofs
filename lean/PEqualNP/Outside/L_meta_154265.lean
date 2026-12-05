import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154265

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154265

theorem PEqualNP.Outside.L_meta_154265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384219936074302975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154265.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154265.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
