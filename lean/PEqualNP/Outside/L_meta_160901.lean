import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160901

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_160901

theorem PEqualNP.Outside.L_meta_160901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723553847880876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160901.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160901.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
