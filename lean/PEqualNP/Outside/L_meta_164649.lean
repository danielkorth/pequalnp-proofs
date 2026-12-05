import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164649

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.not, [1]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164649

theorem PEqualNP.Outside.L_meta_164649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546734219501218559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164649.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164649.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
