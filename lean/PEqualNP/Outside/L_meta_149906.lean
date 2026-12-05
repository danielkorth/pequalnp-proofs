import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149906

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
   ⟨.not, [1]⟩,
   ⟨.not, [3]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149906

theorem PEqualNP.Outside.L_meta_149906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586177581875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149906.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149906.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
