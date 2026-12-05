import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150452

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150452

theorem PEqualNP.Outside.L_meta_150452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3602879702735257600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150452.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150452.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
