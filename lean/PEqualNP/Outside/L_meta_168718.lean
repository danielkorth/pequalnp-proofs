import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168718

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [1, 8]⟩,
   ⟨.and, [0, 9]⟩,
   ⟨.and, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_168718

theorem PEqualNP.Outside.L_meta_168718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442872090876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168718.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168718.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
