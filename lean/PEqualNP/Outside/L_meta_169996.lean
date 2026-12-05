import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169996

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.not, [9]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_169996

theorem PEqualNP.Outside.L_meta_169996 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4502500115742720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169996.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169996.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
