import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157934

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.and, [0, 3]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157934

theorem PEqualNP.Outside.L_meta_157934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649520004473344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157934.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157934.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
