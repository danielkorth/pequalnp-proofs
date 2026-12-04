import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141471

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [5, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_141471

theorem PEqualNP.Outside.L_meta_141471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228412591636480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141471.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141471.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
