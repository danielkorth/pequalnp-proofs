import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170316

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170316

theorem PEqualNP.Outside.L_meta_170316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665687658368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170316.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170316.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
