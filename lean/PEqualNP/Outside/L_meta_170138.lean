import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170138

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170138

theorem PEqualNP.Outside.L_meta_170138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612737904576652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170138.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170138.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
