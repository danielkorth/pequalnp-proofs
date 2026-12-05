import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163314

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.not, [1]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.or, [4, 10]⟩,
   ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_163314

theorem PEqualNP.Outside.L_meta_163314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (858989347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_163314.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163314.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
