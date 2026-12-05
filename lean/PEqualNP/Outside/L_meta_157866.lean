import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157866

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.not, [3]⟩,
   ⟨.and, [1, 10]⟩,
   ⟨.or, [9, 11]⟩,
   ⟨.or, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157866

theorem PEqualNP.Outside.L_meta_157866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12677544782616047567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157866.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157866.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
