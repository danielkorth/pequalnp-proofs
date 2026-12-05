import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166375

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [3, 9]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.or, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_166375

theorem PEqualNP.Outside.L_meta_166375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148952077495173119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166375.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166375.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
