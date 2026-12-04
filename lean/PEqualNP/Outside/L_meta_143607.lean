import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143607

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143607

theorem PEqualNP.Outside.L_meta_143607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470682791935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143607.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143607.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
