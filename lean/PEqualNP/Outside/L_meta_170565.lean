import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
   ⟨.not, [0]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170565

theorem PEqualNP.Outside.L_meta_170565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312635154907200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170565.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170565.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
