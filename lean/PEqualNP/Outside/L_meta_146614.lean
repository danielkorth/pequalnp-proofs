import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146614

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146614

theorem PEqualNP.Outside.L_meta_146614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723353383428423679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146614.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146614.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
