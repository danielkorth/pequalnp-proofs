import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150604

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
   ⟨.not, [6]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [7, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_150604

theorem PEqualNP.Outside.L_meta_150604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567444792934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150604.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150604.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
