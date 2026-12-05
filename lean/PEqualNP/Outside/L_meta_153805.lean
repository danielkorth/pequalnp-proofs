import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153805

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153805

theorem PEqualNP.Outside.L_meta_153805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_153805.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153805.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
