import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167103

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167103

theorem PEqualNP.Outside.L_meta_167103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954631621884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167103.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167103.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
