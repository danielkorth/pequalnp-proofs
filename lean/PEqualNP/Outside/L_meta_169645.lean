import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169645

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169645

theorem PEqualNP.Outside.L_meta_169645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361553175263313920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169645.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169645.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
