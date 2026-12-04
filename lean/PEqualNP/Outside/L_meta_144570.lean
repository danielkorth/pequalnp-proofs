import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144570

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.and, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144570

theorem PEqualNP.Outside.L_meta_144570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859297519616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144570.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144570.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
