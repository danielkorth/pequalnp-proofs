import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151978

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
   ⟨.not, [2]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151978

theorem PEqualNP.Outside.L_meta_151978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072361742080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151978.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151978.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
