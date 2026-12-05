import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168621

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [3, 9]⟩,
   ⟨.or, [1, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168621

theorem PEqualNP.Outside.L_meta_168621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982393049595314124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168621.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168621.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
