import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147880

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147880

theorem PEqualNP.Outside.L_meta_147880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147880.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147880.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
