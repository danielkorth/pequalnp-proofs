import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169897

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
   ⟨.and, [1, 4]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.not, [5]⟩,
   ⟨.not, [4]⟩,
   ⟨.and, [7, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_169897

theorem PEqualNP.Outside.L_meta_169897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187164307456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169897.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169897.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
