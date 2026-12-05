import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159141

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [2, 3]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.or, [0, 2]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.and, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_159141

theorem PEqualNP.Outside.L_meta_159141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835282407193837568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159141.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159141.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
