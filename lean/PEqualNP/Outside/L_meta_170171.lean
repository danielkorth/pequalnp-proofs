import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170171

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
   ⟨.and, [0, 2]⟩,
   ⟨.or, [1, 4]⟩,
   ⟨.not, [3]⟩,
   ⟨.or, [8, 9]⟩,
   ⟨.and, [0, 10]⟩,
   ⟨.or, [9, 11]⟩,
   ⟨.and, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_170171

theorem PEqualNP.Outside.L_meta_170171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321717734307004416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170171.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170171.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
