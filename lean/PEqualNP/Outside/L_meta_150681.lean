import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150681

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150681

theorem PEqualNP.Outside.L_meta_150681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070341001215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150681.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150681.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
