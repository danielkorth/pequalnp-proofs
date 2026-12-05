import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154810

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [3, 7]⟩,
   ⟨.and, [0, 9]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.or, [8, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_154810

theorem PEqualNP.Outside.L_meta_154810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707390230552415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_154810.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154810.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
