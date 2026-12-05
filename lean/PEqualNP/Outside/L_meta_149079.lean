import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149079

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.and, [2, 5]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.and, [1, 10]⟩,
   ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149079

theorem PEqualNP.Outside.L_meta_149079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743392834904077107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149079.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149079.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
