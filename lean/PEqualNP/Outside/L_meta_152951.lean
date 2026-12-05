import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152951

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.and, [2, 4]⟩,
   ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152951

theorem PEqualNP.Outside.L_meta_152951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361564214845156010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152951.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152951.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
