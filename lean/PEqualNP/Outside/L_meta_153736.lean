import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153736

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [7, 9]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.or, [6, 11]⟩,
   ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153736

theorem PEqualNP.Outside.L_meta_153736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56148107464977 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_153736.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153736.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
