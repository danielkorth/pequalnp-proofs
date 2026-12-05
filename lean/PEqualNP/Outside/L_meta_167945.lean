import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167945

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [3, 6]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.not, [0]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [9, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_167945

theorem PEqualNP.Outside.L_meta_167945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144035793071833088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167945.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167945.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
