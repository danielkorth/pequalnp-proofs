import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149211

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
   ⟨.or, [1, 3]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [5, 6]⟩,
   ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149211

theorem PEqualNP.Outside.L_meta_149211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442856689681 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149211.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149211.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
