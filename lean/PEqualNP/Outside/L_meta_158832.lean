import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158832

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
   ⟨.not, [2]⟩,
   ⟨.not, [3]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [9, 10]⟩,
   ⟨.and, [5, 7]⟩,
   ⟨.and, [5, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_158832

theorem PEqualNP.Outside.L_meta_158832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577065792109281280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158832.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158832.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
