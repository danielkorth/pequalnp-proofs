import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153287

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [4]⟩,
   ⟨.and, [0, 1]⟩,
   ⟨.and, [2, 7]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153287

theorem PEqualNP.Outside.L_meta_153287 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996751658975231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_153287.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153287.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
