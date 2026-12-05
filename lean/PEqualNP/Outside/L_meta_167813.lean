import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167813

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.or, [5, 9]⟩,
   ⟨.and, [3, 9]⟩,
   ⟨.or, [2, 11]⟩,
   ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_167813

theorem PEqualNP.Outside.L_meta_167813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416801720512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167813.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167813.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
