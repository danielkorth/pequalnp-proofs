import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150124

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150124

theorem PEqualNP.Outside.L_meta_150124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969069073628945 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150124.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150124.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
