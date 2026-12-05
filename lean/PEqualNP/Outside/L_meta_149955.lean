import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149955

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.not, [3]⟩,
   ⟨.or, [6, 8]⟩,
   ⟨.or, [3, 5]⟩,
   ⟨.and, [9, 10]⟩,
   ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149955

theorem PEqualNP.Outside.L_meta_149955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364192047451340800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149955.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149955.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
