import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148026

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.not, [2]⟩,
   ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148026

theorem PEqualNP.Outside.L_meta_148026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102596343984111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148026.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148026.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
