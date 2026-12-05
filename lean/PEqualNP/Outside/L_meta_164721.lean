import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164721

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
   ⟨.and, [4, 5]⟩,
   ⟨.or, [1, 3]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.and, [0, 2]⟩,
   ⟨.and, [5, 10]⟩,
   ⟨.or, [9, 11]⟩,
   ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_164721

theorem PEqualNP.Outside.L_meta_164721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (81607721011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_164721.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164721.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
