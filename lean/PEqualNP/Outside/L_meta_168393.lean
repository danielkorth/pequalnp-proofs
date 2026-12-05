import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168393

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168393

theorem PEqualNP.Outside.L_meta_168393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187185391197749248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168393.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168393.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
