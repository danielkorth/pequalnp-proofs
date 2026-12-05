import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156014

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [1]⟩,
   ⟨.or, [0, 3]⟩,
   ⟨.not, [7]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156014

theorem PEqualNP.Outside.L_meta_156014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472609775499423793 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156014.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156014.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
