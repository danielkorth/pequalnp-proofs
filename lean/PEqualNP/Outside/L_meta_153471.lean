import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153471

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
   ⟨.not, [4]⟩,
   ⟨.or, [1, 7]⟩,
   ⟨.or, [5, 8]⟩,
   ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153471

theorem PEqualNP.Outside.L_meta_153471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334753488810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_153471.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153471.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
