import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166333

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
   ⟨.not, [0]⟩,
   ⟨.not, [1]⟩,
   ⟨.not, [8]⟩,
   ⟨.or, [3, 8]⟩,
   ⟨.or, [4, 10]⟩,
   ⟨.or, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166333

theorem PEqualNP.Outside.L_meta_166333 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743747292037043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166333.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166333.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
