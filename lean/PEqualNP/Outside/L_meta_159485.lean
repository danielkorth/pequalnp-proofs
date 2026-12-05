import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159485

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.or, [1, 8]⟩,
   ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159485

theorem PEqualNP.Outside.L_meta_159485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764712121107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159485.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159485.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
