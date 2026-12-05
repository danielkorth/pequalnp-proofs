import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166621

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [6, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_166621

theorem PEqualNP.Outside.L_meta_166621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520807664652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166621.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166621.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
