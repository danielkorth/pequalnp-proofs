import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153143

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153143

theorem PEqualNP.Outside.L_meta_153143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8796093024256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_153143.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153143.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
