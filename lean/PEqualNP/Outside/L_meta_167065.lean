import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167065

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167065

theorem PEqualNP.Outside.L_meta_167065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12605204748290682606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167065.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167065.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
