import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144450

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144450

theorem PEqualNP.Outside.L_meta_144450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431699455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144450.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144450.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
