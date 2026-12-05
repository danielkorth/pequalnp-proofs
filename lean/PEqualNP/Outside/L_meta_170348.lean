import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170348

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.or, [3, 9]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [7, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_170348

theorem PEqualNP.Outside.L_meta_170348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897159648051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170348.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170348.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
