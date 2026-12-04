import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141829

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.and, [1, 3]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [4, 8]⟩,
   ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_141829

theorem PEqualNP.Outside.L_meta_141829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481339728112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141829.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141829.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
