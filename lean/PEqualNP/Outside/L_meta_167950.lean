import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167950

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.and, [0, 8]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.or, [7, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_167950

theorem PEqualNP.Outside.L_meta_167950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958778630482432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167950.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167950.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
