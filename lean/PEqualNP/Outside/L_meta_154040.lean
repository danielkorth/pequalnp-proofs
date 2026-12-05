import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154040

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.or, [8, 10]⟩,
   ⟨.or, [8, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_154040

theorem PEqualNP.Outside.L_meta_154040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376563765907215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154040.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154040.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
