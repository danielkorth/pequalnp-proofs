import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166540

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.or, [2, 9]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_166540

theorem PEqualNP.Outside.L_meta_166540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555029412805360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166540.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166540.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
