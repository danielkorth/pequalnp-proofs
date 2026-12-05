import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148288

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [6, 9]⟩,
   ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148288

theorem PEqualNP.Outside.L_meta_148288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259538075340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148288.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148288.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
