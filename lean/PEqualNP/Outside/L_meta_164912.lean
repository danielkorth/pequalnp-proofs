import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164912

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.and, [5, 8]⟩,
   ⟨.not, [4]⟩,
   ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164912

theorem PEqualNP.Outside.L_meta_164912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (246148870701056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164912.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164912.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
