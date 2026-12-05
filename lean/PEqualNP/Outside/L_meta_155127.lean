import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155127

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155127

theorem PEqualNP.Outside.L_meta_155127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785147619639347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_155127.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155127.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
