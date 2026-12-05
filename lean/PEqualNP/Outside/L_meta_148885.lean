import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148885

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
   ⟨.and, [3, 4]⟩,
   ⟨.or, [6, 7]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148885

theorem PEqualNP.Outside.L_meta_148885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14703140132560309260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148885.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148885.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
