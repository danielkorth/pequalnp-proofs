import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169040

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.and, [1, 2]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [9, 10]⟩,
   ⟨.and, [0, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169040

theorem PEqualNP.Outside.L_meta_169040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829381933402752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169040.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169040.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
