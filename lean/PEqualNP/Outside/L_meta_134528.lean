import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134528

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
   ⟨.or, [2, 4]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [7, 9]⟩,
   ⟨.not, [13]⟩,
   ⟨.or, [8, 12]⟩,
   ⟨.or, [10, 14]⟩,
   ⟨.or, [11, 15]⟩,
   ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134528

theorem PEqualNP.Outside.L_meta_134528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862196950961483005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_134528.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134528.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
