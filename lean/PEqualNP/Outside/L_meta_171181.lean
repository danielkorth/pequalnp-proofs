import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171181

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.and, [2, 8]⟩,
   ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_171181

theorem PEqualNP.Outside.L_meta_171181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073452712112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171181.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171181.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
