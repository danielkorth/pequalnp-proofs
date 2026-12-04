import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146680

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [3, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_146680

theorem PEqualNP.Outside.L_meta_146680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278203136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146680.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146680.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
