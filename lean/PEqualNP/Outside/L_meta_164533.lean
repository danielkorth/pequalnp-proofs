import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164533

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.and, [0, 4]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [7, 9]⟩,
   ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164533

theorem PEqualNP.Outside.L_meta_164533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070845169646 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164533.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164533.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
