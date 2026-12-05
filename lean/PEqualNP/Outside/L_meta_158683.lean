import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158683

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [0, 2]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158683

theorem PEqualNP.Outside.L_meta_158683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709527295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158683.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158683.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
