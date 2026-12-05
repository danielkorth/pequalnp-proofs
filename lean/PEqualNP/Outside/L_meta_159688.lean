import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159688

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.or, [2, 5]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [5, 9]⟩,
   ⟨.or, [8, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_159688

theorem PEqualNP.Outside.L_meta_159688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427651650031375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159688.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159688.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
