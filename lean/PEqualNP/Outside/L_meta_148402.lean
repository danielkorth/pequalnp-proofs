import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148402

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.not, [0]⟩,
   ⟨.and, [7, 10]⟩,
   ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148402

theorem PEqualNP.Outside.L_meta_148402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463800221516002677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148402.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148402.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
