import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165293

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.and, [0, 6]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [7, 8]⟩,
   ⟨.or, [4, 9]⟩,
   ⟨.and, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165293

theorem PEqualNP.Outside.L_meta_165293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949822464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165293.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165293.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
