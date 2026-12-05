import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153071

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.and, [6, 9]⟩,
   ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153071

theorem PEqualNP.Outside.L_meta_153071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757396431493713373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_153071.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153071.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
