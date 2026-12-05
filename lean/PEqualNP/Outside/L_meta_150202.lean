import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150202

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.not, [5]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.or, [0, 10]⟩,
   ⟨.not, [10]⟩], 12⟩

end PEqualNP.Outside.L_meta_150202

theorem PEqualNP.Outside.L_meta_150202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567663752051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150202.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150202.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
