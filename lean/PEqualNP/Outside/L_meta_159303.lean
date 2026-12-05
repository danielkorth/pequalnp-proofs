import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159303

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.or, [2, 7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159303

theorem PEqualNP.Outside.L_meta_159303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602842472448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159303.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159303.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
