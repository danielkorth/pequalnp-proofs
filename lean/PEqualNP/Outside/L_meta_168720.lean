import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168720

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
   ⟨.not, [3]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [2, 10]⟩,
   ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168720

theorem PEqualNP.Outside.L_meta_168720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14074822580633850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168720.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168720.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
