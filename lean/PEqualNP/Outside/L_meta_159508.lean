import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159508

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [1, 5]⟩,
   ⟨.and, [0, 7]⟩,
   ⟨.or, [2, 9]⟩,
   ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_159508

theorem PEqualNP.Outside.L_meta_159508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082791374503069888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159508.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159508.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
