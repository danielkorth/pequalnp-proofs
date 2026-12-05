import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167028

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.not, [3]⟩,
   ⟨.not, [5]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [7, 9]⟩,
   ⟨.not, [10]⟩,
   ⟨.and, [6, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_167028

theorem PEqualNP.Outside.L_meta_167028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095216712959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167028.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167028.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
