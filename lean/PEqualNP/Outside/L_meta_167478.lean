import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167478

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
   ⟨.not, [6]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167478

theorem PEqualNP.Outside.L_meta_167478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855150076108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167478.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167478.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
