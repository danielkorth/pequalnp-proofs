import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165067

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [2, 4]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165067

theorem PEqualNP.Outside.L_meta_165067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940239236156917896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165067.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165067.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
