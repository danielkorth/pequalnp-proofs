import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158221

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.not, [9]⟩,
   ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_158221

theorem PEqualNP.Outside.L_meta_158221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884633464817 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158221.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158221.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
