import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153215

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.or, [1, 8]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [7, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_153215

theorem PEqualNP.Outside.L_meta_153215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281255933378508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_153215.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153215.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
