import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155027

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
   ⟨.or, [0, 6]⟩,
   ⟨.and, [1, 2]⟩,
   ⟨.or, [7, 8]⟩,
   ⟨.and, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155027

theorem PEqualNP.Outside.L_meta_155027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861734294874291968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_155027.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155027.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
