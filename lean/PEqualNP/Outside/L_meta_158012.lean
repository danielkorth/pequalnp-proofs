import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158012

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.and, [1, 6]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158012

theorem PEqualNP.Outside.L_meta_158012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609757696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158012.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158012.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
