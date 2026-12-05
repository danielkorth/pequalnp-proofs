import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154074

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [4, 7]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154074

theorem PEqualNP.Outside.L_meta_154074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4900141572265397452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154074.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154074.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
