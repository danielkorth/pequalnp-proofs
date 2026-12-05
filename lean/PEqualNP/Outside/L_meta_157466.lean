import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157466

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.and, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157466

theorem PEqualNP.Outside.L_meta_157466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261800035687115264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157466.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157466.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
