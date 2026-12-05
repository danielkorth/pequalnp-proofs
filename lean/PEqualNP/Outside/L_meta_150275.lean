import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150275

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [0, 9]⟩,
   ⟨.or, [7, 10]⟩,
   ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_150275

theorem PEqualNP.Outside.L_meta_150275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373278005259337471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150275.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150275.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
