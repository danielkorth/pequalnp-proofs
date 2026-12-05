import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166199

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [1, 6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.and, [0, 9]⟩,
   ⟨.or, [3, 10]⟩,
   ⟨.and, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166199

theorem PEqualNP.Outside.L_meta_166199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248182113796096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166199.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166199.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
