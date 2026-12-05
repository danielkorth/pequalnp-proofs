import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150696

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150696

theorem PEqualNP.Outside.L_meta_150696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546757310386274303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150696.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150696.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
