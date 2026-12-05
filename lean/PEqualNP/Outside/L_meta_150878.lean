import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150878

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
   ⟨.or, [1, 3]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.not, [10]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [6, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_150878

theorem PEqualNP.Outside.L_meta_150878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738558887394043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_150878.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150878.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
