import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168984

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168984

theorem PEqualNP.Outside.L_meta_168984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948935130379190271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168984.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168984.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
