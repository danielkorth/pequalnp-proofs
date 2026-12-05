import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157570

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.not, [1]⟩,
   ⟨.not, [3]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.or, [5, 11]⟩,
   ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157570

theorem PEqualNP.Outside.L_meta_157570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13386956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157570.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157570.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
