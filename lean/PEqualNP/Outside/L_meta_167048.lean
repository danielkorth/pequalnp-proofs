import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167048

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167048

theorem PEqualNP.Outside.L_meta_167048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071553613824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167048.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167048.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
