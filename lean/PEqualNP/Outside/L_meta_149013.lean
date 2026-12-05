import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149013

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.and, [0, 5]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.and, [3, 8]⟩,
   ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149013

theorem PEqualNP.Outside.L_meta_149013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724874259660800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149013.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149013.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
