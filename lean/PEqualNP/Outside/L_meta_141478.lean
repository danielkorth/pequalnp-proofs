import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141478

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141478

theorem PEqualNP.Outside.L_meta_141478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270582939711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141478.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141478.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
