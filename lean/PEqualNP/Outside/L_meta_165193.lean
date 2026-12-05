import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.and, [2, 8]⟩,
   ⟨.or, [1, 9]⟩,
   ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165193

theorem PEqualNP.Outside.L_meta_165193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328090069237760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165193.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165193.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
