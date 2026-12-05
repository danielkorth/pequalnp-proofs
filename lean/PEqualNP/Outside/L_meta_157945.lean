import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157945

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157945

theorem PEqualNP.Outside.L_meta_157945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778141555916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157945.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157945.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
