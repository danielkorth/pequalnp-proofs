import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170560

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.not, [5]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.not, [10]⟩,
   ⟨.and, [9, 11]⟩,
   ⟨.or, [3, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_170560

theorem PEqualNP.Outside.L_meta_170560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375248338686967557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170560.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170560.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
