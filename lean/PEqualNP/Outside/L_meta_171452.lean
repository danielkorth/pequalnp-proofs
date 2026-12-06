import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171452_aux

open PEqualNP.CircuitLowerBounds

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def shiftG (N : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (N + ·)⟩

def feeder {N : ℕ} : Bool ⊕ Fin N → Gate
  | Sum.inl true => ⟨GateOp.and, []⟩
  | Sum.inl false => ⟨GateOp.or, []⟩
  | Sum.inr i => ⟨GateOp.or, [(i : ℕ)]⟩

theorem wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepW x := rfl

theorem shift_fold (N : ℕ) (x : List Bool) (hx : x.length = N) (gs : List Gate) :
    ∀ w : List Bool, (gs.map (shiftG N)).foldl stepW (x ++ w) = x ++ gs.foldl stepW w := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih =>
    intro w
    simp only [List.map_cons, List.foldl_cons]
    have : stepW (x ++ w) (shiftG N g) = x ++ stepW w g := by
      simp only [stepW, shiftG, List.map_map, List.append_assoc]
      congr 4
      apply List.map_congr_left
      intro i _
      simp [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
    rw [this, ih]

theorem feeder_fold {N : ℕ} (x : Fin N → Bool) (ps : List (Bool ⊕ Fin N)) :
    ∀ z : List Bool, (ps.map feeder).foldl stepW (List.ofFn x ++ z)
      = List.ofFn x ++ z ++ ps.map (Sum.elim (fun b => b) x) := by
  induction ps with
  | nil => intro z; simp
  | cons p ps ih =>
    intro z
    simp only [List.map_cons, List.foldl_cons]
    have : stepW (List.ofFn x ++ z) (feeder p) = List.ofFn x ++ (z ++ [Sum.elim (fun b => b) x p]) := by
      rcases p with b | i
      · cases b <;> simp [stepW, feeder, GateOp.eval]
      · have hi : (i : ℕ) < (List.ofFn x).length := by simp
        simp [stepW, feeder, GateOp.eval, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi]
    rw [this, ih]
    simp

end PEqualNP.Outside.L_meta_171452_aux

open PEqualNP.Outside.L_meta_171452_aux in
theorem PEqualNP.Outside.L_meta_171452 : (
  ∀ (N n' : ℕ) (pr : Fin n' → Bool ⊕ Fin N) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.FanInTwo C →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size = C.size + n' ∧
      ∀ x : Fin N → Bool,
        D.eval (List.ofFn x) = C.eval (List.ofFn (fun t : Fin n' => Sum.elim (fun b : Bool => b) x (pr t)))
  ) := by
  intro N n' pr C hC
  refine ⟨⟨(List.ofFn pr).map feeder ++ C.gates.map (shiftG N), N + C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_ofFn] at hg
    rcases hg with ⟨p, _, rfl⟩ | ⟨g', hg', rfl⟩
    · rcases p with (_ | _) | i <;> simp [feeder]
    · obtain ⟨h1, h2⟩ := hC g' hg'
      exact ⟨h1, by simpa [shiftG] using h2⟩
  · simp [PEqualNP.CircuitLowerBounds.Circuit.size]; omega
  · intro x
    have hy : (List.ofFn pr).map (Sum.elim (fun b => b) x)
        = List.ofFn (fun t : Fin n' => Sum.elim (fun b : Bool => b) x (pr t)) := by
      rw [List.map_ofFn]; rfl
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, List.foldl_append]
    have h0 := feeder_fold x (List.ofFn pr) []
    simp only [List.append_nil] at h0
    rw [h0, hy, shift_fold N _ (by simp) C.gates]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
