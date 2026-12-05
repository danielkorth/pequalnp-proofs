import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156128

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
   ⟨.and, [3, 6]⟩,
   ⟨.and, [0, 5]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_156128

theorem PEqualNP.Outside.L_meta_156128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6052837903413805056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156128.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156128.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
