import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168902

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.not, [4]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168902

theorem PEqualNP.Outside.L_meta_168902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (185439508036860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168902.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168902.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
