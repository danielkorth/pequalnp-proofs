import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157196

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_157196

theorem PEqualNP.Outside.L_meta_157196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4268061370294992895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157196.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157196.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
