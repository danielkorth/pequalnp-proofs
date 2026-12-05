import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163748

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.and, [2, 4]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [5, 9]⟩,
   ⟨.and, [0, 10]⟩,
   ⟨.not, [11]⟩,
   ⟨.or, [8, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_163748

theorem PEqualNP.Outside.L_meta_163748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382338257442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_163748.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163748.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
