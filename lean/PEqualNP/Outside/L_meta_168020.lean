import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168020

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.and, [2, 7]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168020

theorem PEqualNP.Outside.L_meta_168020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230584300330811391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168020.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168020.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
