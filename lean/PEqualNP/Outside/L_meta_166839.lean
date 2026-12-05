import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166839

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [6, 9]⟩,
   ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166839

theorem PEqualNP.Outside.L_meta_166839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767257870663935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166839.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166839.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
