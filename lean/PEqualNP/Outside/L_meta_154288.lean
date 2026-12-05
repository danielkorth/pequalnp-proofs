import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154288

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [6, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_154288

theorem PEqualNP.Outside.L_meta_154288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280396939984645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154288.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154288.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
