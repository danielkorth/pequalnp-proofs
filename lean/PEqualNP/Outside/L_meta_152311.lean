import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152311

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
   ⟨.and, [2, 6]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [5, 9]⟩,
   ⟨.and, [7, 10]⟩,
   ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152311

theorem PEqualNP.Outside.L_meta_152311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480325742592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152311.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152311.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
