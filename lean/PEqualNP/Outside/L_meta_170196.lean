import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170196

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [0, 2]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170196

theorem PEqualNP.Outside.L_meta_170196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881605235584819072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170196.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170196.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
