import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164778

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.or, [3, 5]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164778

theorem PEqualNP.Outside.L_meta_164778 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949813845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164778.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164778.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
