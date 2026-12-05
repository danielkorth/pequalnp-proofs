import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167561

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.not, [2]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167561

theorem PEqualNP.Outside.L_meta_167561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18016925225757243912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167561.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167561.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
