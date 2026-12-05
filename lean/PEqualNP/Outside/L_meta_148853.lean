import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148853

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [0, 5]⟩,
   ⟨.and, [9, 10]⟩,
   ⟨.and, [6, 9]⟩,
   ⟨.and, [7, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_148853

theorem PEqualNP.Outside.L_meta_148853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899634462687232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148853.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148853.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
