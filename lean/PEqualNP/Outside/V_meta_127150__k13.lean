import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127150__k13
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by
  funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = Nat.testBit r 0 := by
  rw [Nat.testBit_zero]
  show (r % 2 == 1) = decide (r % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] T V) (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hbt0 : T.testBit 0 = false := by
    have := (baseOK_ok hB).2.1
    unfold plainWord at this; rw [bit_W] at this; simpa using this
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => mono) (Or.inl hbt0) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    have run' : Live false (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hm k (by omega) run'
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hf k (by omega) run'

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 0 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem table2_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    (wit : Circuit) (hmono : PEqualNP.MetaComplexity.Monotone2 wit) (hsz : wit.size ≤ V)
    (hwit : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T x)
    (s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ s at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    refine ⟨?_, (legal g hg).2⟩
    rcases (legal g hg).1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · simp only [Set.mem_singleton_iff] at h1
      have hnt := mono g hg
      simp [isNot, h1] at hnt
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have hbt0 : T.testBit 0 = false := by
      have := (baseOK_ok hB).2.1
      unfold plainWord at this; rw [bit_W] at this; simpa using this
    have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes hB hf k (by omega) run'
    exact ⟨wit, hmono, by omega, hwit⟩

def fOf5 (T : Nat) (x : Fin 5 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs5 : List Sig := rootsW [0, 1, 2, 3, 4]
def sample5 (r : Row) (i : Fin 5) : Bool := bit r (theInputs5.getD i.val zero)
theorem theList5 : List.ofFn (fun i : Fin 5 => theInputs5.getD i.val zero) = theInputs5 := rfl
theorem sampled5 (r : Row) : List.ofFn (sample5 r) = theInputs5.map (bit r) := by rw [← theList5, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample5_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample5 r) = r.val % 32 := by decide +kernel
theorem theTable5 {T64 T32 : Nat} (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32)) :
    ∀ r : Row, bit r (W T64) = fOf5 T32 (sample5 r) := by
  intro r; rw [bit_W, hExt]; simp only [fOf5, sample5_ti]
theorem theEval5 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs5).getD i zero) = (C.wires (List.ofFn (sample5 r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled5]; rfl

theorem physical5 {T32 T64 : Nat} {E}
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = fOf5 T32 x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true (W T64) k theInputs5.toFinset := by
  have b := baseOK_ok hB
  have hbw : bit 0 (W T64) = false := by simpa [plainWord] using b.2.1
  have goalEq : (execute C.gates theInputs5).getD C.output zero = W T64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval5 C legal C.output r).trans ((computes (sample5 r)).trans (theTable5 hExt r).symm)
  have out := get_rep (u := true) (execute C.gates theInputs5) C.output
  unfold Repr at out
  rw [goalEq, nrm_id hbw] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates theInputs5 legal (by simp) b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs5 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs5.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs5 a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes5 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4] E = true) (low : LowN u [0, 1, 2, 3, 4] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs5.toFinset := by
  intro k small run
  have nd : theInputs5.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs5 nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs5.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem twonot5_mono {T32 T64 V : Nat} {E}
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hf : LowN true [0, 1, 2, 3, 4] T64 (V - 1))
    (wit : Circuit)
    (hmono : ∀ g ∈ wit.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hsz : wit.gates.length ≤ V)
    (hwit : ∀ x : Fin 5 → Bool, wit.eval (List.ofFn x) = fOf5 T32 x) :
    ∀ (gates : List Gate) (o : Nat),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j k : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → (gates.get k).op = GateOp.not → i = j ∨ i = k ∨ j = k) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = fOf5 T32 x) →
      ∃ (gates' : List Gate) (o' : Nat),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 5 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = fOf5 T32 x := by
  classical
  intro gates o legal _ correct
  by_cases mono : ∀ g ∈ gates, isNot g = false
  · exact ⟨gates, o, fun g hg => ⟨mono_ops gates legal mono g hg, (legal g hg).2⟩, Nat.le_refl _, correct⟩
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : gates.countP (fun q => !isNot q) < gates.length := by
      rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical5 hExt hB ⟨gates, o⟩ legal correct
    dsimp only at hk
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes5 hB hf k (by omega) run
    exact ⟨wit.gates, wit.output, hmono, by omega, hwit⟩

def tabG (t : List (List Nat)) (i : Nat) : Nat :=
  match nth t (Nat.div i 64) with
  | some c => (match nth c (Nat.mod i 64) with | some v => v | none => 0)
  | none => 0
def rdSt (t : List (List Nat)) (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => tabG t (Nat.mod x (Nat.pow 2 b)) :: rdSt t b n (Nat.div x (Nat.pow 2 b))
def rdLv (t : List (List Nat)) (b : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n + 1, x => rdSt t b (Nat.mod x 16) (Nat.div x 16) ::
      rdLv t b n (Nat.div (Nat.div x 16) (Nat.pow 2 (Nat.mul b (Nat.mod x 16))))
def rdH (n1 cb rb : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | f + 1, c, lc, x =>
    bif Nat.beq (Nat.mod x 2) 0 then lc :: rdH n1 cb rb f c lc (Nat.div x 2)
    else bif Nat.beq (Nat.mod x 4) 1 then Nat.add n1 c :: rdH n1 cb rb f (Nat.add c 1) lc (Nat.div x 4)
    else bif Nat.beq (Nat.mod x 8) 3 then
      Nat.mod (Nat.div x 8) (Nat.pow 2 cb) ::
        rdH n1 cb rb f c (Nat.mod (Nat.div x 8) (Nat.pow 2 cb)) (Nat.div (Nat.div x 8) (Nat.pow 2 cb))
    else Nat.add n1 (Nat.mod (Nat.div x 8) (Nat.pow 2 rb)) ::
      rdH n1 cb rb f c lc (Nat.div (Nat.div x 8) (Nat.pow 2 rb))

def WT : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc,0x8888888888888888,0xf000f000f000f0,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0x3030303030303030,0x7500750075007500,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xee00ee00ee00ee00,0xef00ef00ef00ef00,0xecececececececec,0xec00ec00ec00ec00,0xa0a0a0a0a0a0a0a0,0xdcdcdcdcdcdcdcdc,0x2020202020202020,0xe0e0e0e0e0e0e0e0,0x1010101010101010,0xd0d0d0d0d0d0d0d0,0x5050505050505050,0x2222222222222222,0xaa00aa00aa00aa00,0x5500550055005500,0xfcfcfcfcfcfcfcfc,0xdd00dd00dd00dd00,0xddccddccddccddcc,0xf2f2f2f2f2f2f2f2,0xcececececececece,0xf500f500f500f500,0xcf00cf00cf00cf00,0xf000f000f000f00,0xffff0000ffff0000,0xa8a8a8a8a8a8a8a8,0xff000000ff000000,0xff000000ff00,0xf3f30000f3f30000,0xfff0fff0fff0fff0,0xaaa0aaa0aaa0aaa0,0xf300f300f300f300,0xff030000ff030000,0xfc00fc00fc00fc,0xf0ff0000f0ff0000,0xf5ff0000f5ff0000,0x3333000033330000,0xa8a0a8a0a8a0a8a0,0xf0f00000f0f00000,0xff000000ff0000,0xf0f00000f0f0000,0xf3f3f0f0f3f3f0f0,0xfcf0fcf0fcf0fcf0,0xff0cff0cff0cff0c,0xc0c0c0c0c0c0c0c,0xf0fcf0fcf0fcf0fc,0xff330000ff330000,0xa000a000a000a00,0x545c545c545c545c,0xfc00fc00fc00fc00,0xf3f0f3f0f3f0f3f0,0x8aa08aa08aa08aa],[0xaa00aa00aa00aa,0xfff3ff00fff3ff00,0xa8a8aaaaa8a8aaaa,0xffccffccffccffcc,0xa8a0aaaaa8a0aaaa,0xf3fcf3fcf3fcf3fc,0xff00ff00ff00ff0,0xf00f0000f00f0000,0xaaa0aaaaaaa0aaaa,0xa2a20000a2a20000,0x808aaaa0808aaaa,0x3300330033003300,0xf3000000f30000,0x303000003030000,0x20a020a020a020a,0x5450545054505450,0xfcf00000fcf00000,0x30f0000030f0000,0x33cc33cc33cc33cc,0xcc00cc00cc00cc00,0x33f033f033f033f0,0xccf0ccf0ccf0ccf0,0xff0f0000ff0f0000,0xf0f30000f0f30000,0xa0a8a0a8a0a8a0a8,0xa020a020a020a02,0xf0fc0000f0fc0000,0xf0300000f030000,0xaa220000aa220000,0x88aaaa0088aaaa,0xf0300000f0300000,0xfff3f0f0fff3f0f0,0xc0f0f000c0f0f0,0xccc0ccc0ccc0ccc0,0x3330333033303330,0x8880888088808880,0x2220222022202220,0xaaa00000aaa00000,0xcccc0000cccc0000,0xa0aa0000a0aa0000,0x3033000030330000,0xf0000000f0000,0xffc0ffc0ffc0ffc0,0x3f003f003f003f00,0xff30ff30ff30ff30,0xf0c0f0c0f0c0f0c,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc,0xccfcccfcccfcccfc,0xcc0ccc0ccc0ccc0c,0xc0c0c0c0c0c0c0c0,0xaaaaaaaa,0xfcfcfc00fc00fc00,0xa2a20202a2a20202,0xffffff00fff0ff00,0xffffffff00000000,0xc00fc000c00fc,0xa0a0a0a0aaaaaaaa,0xffff000000000000,0xfcfcfcfcfcfc,0xfff0ff00fff0ff00,0xa0a00000aaaaaaaa,0xffffffff0c0cfcfc,0xffffff00ff00ff00],[0xaaaaaaaa02020202,0xaaaa020202020202,0xaaaa0202a2a20202,0xfcfcfc00fcf0fc00,0xc0c0c0caeaeaeae,0x5c5cfcfc5c5cfcfc,0xc0cfcfc0c0cfcfc,0xaaaaaaaa00000000,0xfc00fc00fc,0xaaaaaa00aa00aa00,0xa2a2a2a2a2a2a2a2,0xffffffff0c0c0c0c,0xffff0000f0f00000,0xf0f0f0f00000000,0xfcfcfcfc,0xc0c00000c0c0000,0xfcfc0000fcfc0000,0x5d5d00005d5d0000,0xf0fffff00000000,0xf0fff000f00ff00,0xff00ff000c00fc,0x5c5c00005c5c0000,0xffa2ff02ffa2ff02,0xf3f3030300000000,0xaeaefefeaeaefefe,0xf0f00fc000c00fc,0xf0f000fcf0fc00fc,0xffffff00ff03ff00,0xaaaafefefefefefe,0xa0a0a0a00a0a0a0a,0xfcfc0c0cfcfc,0xfcfc00fcf0fc00fc,0xfc000c00fc,0xfc0cfc0cfc0cfc0c,0xfc00fc00fc00,0xaaaafe02fe02fe02,0xa0a0a0a0a2a2a2a2,0x5050f2f2f2f2f2f2,0xff000f00ff00,0xcccccccc,0x5050f0f0fafafafa,0x5050f0f05050f0f0,0xa2a2a2a2,0x5050f0f0dcdcfcfc,0x5c00fc005c00fc,0xffffffffa2a2a2a2,0xfca8fc00fc00fc00,0xaaaa0000aaaa0000,0xf0f0f0f0fcfcfcfc,0xaaaa0a0aaaaa,0xffffff00ff33ff00,0xaaaa0000a0a00000,0xfcfcfcccfcccfccc,0xc0c0ccc0ccc0ccc,0xffa2ff00ffa2ff00,0xfffffffff0f0f0f0,0xf3f3f3f300000000,0xaaaaaaaa22222222,0xffaaff00ff22ff00,0xa2a22222a2a22222,0xaaaa222222222222,0xff0fff00ff00ff00,0xf0f0f000f000f00,0xfffffffff0f00000],[0xaaaaaaaaa2a20202,0xffff00000c0c0000,0xfff3ff03ff00ff00,0xf0f00000fcfcfcfc,0xff03ffff00000000,0xffff00fc00fc00fc,0xfffcff00ff00ff00,0xffff000003030000,0xf00ff000f00ff00,0xa2a2a2a202020202,0xf0f0f0ff0f0f0f0,0xffff00fcf0fc00fc,0xa0a0aaaaaaaaaaaa,0xfffffc00fcf0fc00,0xfc000c00fc00,0xffff030300000000,0xa2a20202aaaa0202,0xffaaff00ff02ff00,0xff0fff0f00000000,0xaaaaaaaafefefefe,0xff00ff00ff00,0xffaaff02ff02ff02,0x5500fd00fd00fd00,0x55550000fdfd0000,0xf0f00000f0f0,0xc0caeaeaeaeaeae,0x8080808aaaaaaaa,0xa0a00000a2a22222,0xaaaaaaaa88888888,0xf0f0f0f0c0c0c0c,0xfff0ff00fff3ff00,0x88888888aaaaaaaa,0xccccfcfcfcfcfcfc,0x5555ff005f50ff00,0xf8f8f8f8f8f8f8f8,0xaaaa000000000000,0x5555ffff00000000,0x55550000ffff0000,0xfff2ff00fff2ff00,0x5f5f5f5f02020202,0xffffffff22222222,0xfdfd0000f0f00000,0xffff0000,0x5f5f5f5f00000000,0xafaf0f0f00000000,0x22222222f2f2f2f2,0xf2f22222f2f22222,0xf0f00000ffff0000,0xaaaaaaaa0000aaaa,0xcccccc00cc00cc00,0x4c4c4c4c4c4c4c4c,0xfcfcfcfcf0f0f0f0,0xf5f50000f5f50000,0xffff0000f5f50000,0xa0a0a0a,0xaeae0c0caeae0c0c,0xfdfd0000f5f50000,0xfafaf0f0fafaf0f0,0xfafaf0f0f0f0f0f0,0xffaaff00ff00ff00,0xf0f0f0f0fafaf0f0,0xf5f5fffff0f0f0f0,0xffffff00ffffff00,0xaaaa000022220000],[0xa0a00000aaaa0000,0xfafa0000f0f00000,0xaeaeaeae0c0c0c0c,0xfcfc0000f0f00000,0xf0f00000fcfccccc,0xa0aaaaa0a0aaaaa,0xffffccccfcfccccc,0xf0f0f0f0fafafafa,0xf0f00000fafa0000,0xffff000055550000,0xc0cffff00000000,0xcccccccc00000000,0xf0f00000fafaaaaa,0x3333330033003300,0xf0f0f000f000f000,0xa200a200a200a2,0xa2a2a2a200000000,0xf0f0f0f0,0xff00ff00000000,0xaaaaaaaa0a0a0a0a,0xffff0c0c0c0c0c0c,0xaa00aa00220022,0xffff000033330000,0xffffffff0c0ccccc,0xc0ccccc0c0ccccc,0xa2a2aaaaa2a2aaaa,0xfcfc0000fcfc,0xff0fff0fff00ff00,0xaaaaaaaa0202aaaa,0xff00ff00fffcff00,0xcccccccccccc,0xf0f000000000000,0xfc000000fc0000,0xc0cfcfc,0xfcfc000000000000,0xc0c0c0cfcfcfcfc,0xf0f0f0f000000000,0xffff0303f0f00000,0xaaaaaaaaaaaa,0xfcfcfcfc0c0c0c0c,0xa000a000aa00aa,0xfcfcfcfc00000000,0xa0aaaaa0000aaaa,0xc0cfcfc0000fcfc,0xaaa2aaa2aaa2aaa2,0xaaaaaaaaaa02aa02,0xfcfcfcfc0000fcfc,0xff0cff00ff0cff00,0xff00ff00fffcfffc,0xa0a0a0a000000000,0xaa00aa00020002,0xaaaa000002020000,0xffffa2a200000000,0xffffa2a2,0xffffffffff00ff00,0xffffffff0000f0f0,0xffff0f0f00000000,0xffff0000f0f0,0xa2a2ffffa2a2a2a2,0xa2a20000a2a2a2a2,0xffffffffcccccccc,0xaeaeaeaeaeaeaeae,0xa0a0a0a0aeaeaeae,0xa2a2a2a2a2a2],[0xa2a2a2a20000a2a2,0xff02ff02ff02ff02,0xfdfd0000fdfd0000,0x202020202020202,0xf2f2f0f0f2f2f0f0,0xfcfc0c0cfcfc0c0c,0x202a2a20202a2a2,0xafafafafa2a2a2a2,0xaaa2aa00aaa2aa00,0xf030f000f030f00,0xfff3ff00,0x808aaaaaaaaaaaa,0xfff3ff00ff00ff00,0xff00ff00fff3ff00,0xa2a20000aaaaaaaa,0xaaaaa2a2aaaa,0xa2a2aaaa0000aaaa,0xa0a0a0a0a2a2aaaa,0xffccff00ffccff00,0xff33ff00ff33ff00,0x22222222aaaaaaaa,0x30303030c0c0c0c,0xfcfcccccfcfccccc,0xfffcff00fff0ff00,0x300ff000f00ff00,0xf3f3f3f3fcfcfcfc,0xf0fffff0c0ccccc,0xffff0000cccc0000,0xa0a0aaaaa2a2aaaa,0xa0a0a0a022222222,0xff0fff0fff0cff0c,0xf0f00000f3f30000,0xf0f05050f0f05050,0xf050f050f0d0f0d0,0x5050f0f0d0d0f0f0,0xf0f05050f0f0d0d0,0xffff00000000,0xaaaa0a0a22220202,0xf0f0f000f0f0f000,0xaaaa000022222222,0xf0f00000f0f0f0f0,0xf3f3f3f3f0f0f0f0,0xaaaa0a0aaaaa0a0a,0xf0f00000fcfc0000,0xaaaa0a0aaaaa0202,0xf0f0f000fcfcfc00,0xaaaa0000aaaaaaaa,0xff00ff00ffccffcc,0x3333333300000000,0x202222202022222,0xff00fff0ff00,0xf0f0f0f0f0f0,0xa2a2a2a222222222,0xfcfcfcfccccccccc,0xc0c0c0ccccccccc,0xffaaff00ffa0ff00,0xaa88aa88aa88aa88,0xffccff00ffc0ff00,0xaaaa2222a2a22222,0xf0f0fcfcfcfcfcfc,0xff33ff00ff30ff00,0xaaaaaa00aaa0aa00,0x3333330033303300,0xccccccccfcfcfcfc],[0xcccccccc0c0c0c0c,0xffffffff0000aaaa,0xff80ff80ff88ff88,0xececececeeeeeeee,0xec00ec00ee00ee,0x2020202022222222,0xff4cff4cff44ff44,0x4c4c4c4c44444444,0xff00ff00ff0aff0a,0xffff0000ffff0a0a,0xffa0ffa0ffaaffaa,0xffa0ff00ffaaff00,0xff00a000ff00aa,0xff00ffa0ff00ffaa,0xa0a00000aaaa,0xff5fff00ff55ff00,0xff00cc00ff00cc,0xffffcccc,0xa0a0ececaaaaeeee,0xa0a02020aaaa2222,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0xff00ffccff00ffcc,0xffffffff0000cccc,0xfffff0f0,0xa0a00000aaaa0a0a,0xccccfcfcccccfcfc,0xcccc0c0ccccc0c0c,0xffffff00,0xaaaa0a0a0a0a0a0a,0xcccc0c0c0c0c0c0c,0xfcfcfcf0fcf0fcf0,0xf0f00000f0ff0000,0xf2f20000f2f20000,0xd0d00000d0d0000,0xdddd0000dddd0000,0xf0f0f0f02020202,0xffff000022220000,0xdddddddd00000000,0xfdfdfdfdf0f0f0f0,0x22220000ffff0000,0xa0a00000a0a00000,0x5f5f00005f5f0000,0x50505050f0f0f0f0,0xa0a0aaaaa0a0aaaa,0xf2f2f2f222222222,0xf0f0000ffff0000,0xddddddddd0d0d0d0,0xaaaaaaaaa0a0a0a0,0xffff00000f0f0000,0x2f2f2f2f22222222,0xffff222222222222,0x22222222ffff2222,0xffffffffa0a0a0a0,0xffffffff4c4c4c4c,0xffa0ff00ffa0ff00,0xffff0000a0a00000,0xa0a00000ffff0000,0xf0f0f0f050505050,0x2222aaaa2222aaaa,0xececececa0a0a0a0,0xa0a0a0a0ecececec,0xffffa0a0a0a0a0a0,0xa0a0a0a0ffffa0a0],[0xf7f70000f7f70000,0xa0a00000a0a0000,0xf5f50000ffff0000,0xa0a0a0a00000000,0xffffffff0a0a0a0a,0xffff00000a0a0000,0xa0a0000ffff0000,0x20202020a0a0a0a,0x33330000ffff0000,0xa0a0a0a02020202,0xa0a0a0a0a0a,0xa0a0a0a00000a0a,0x4c4ccccc4c4ccccc,0xffffffff5050f0f0,0xffffffffaaaa0000,0xf0f0f0f0a0a0000,0xaaaa0000,0xcccccccc44444444,0x2a2a00002a2a0000,0x2a2a2a2a2a2a2a2a,0x22220000aaaa0000,0xa0a0000aaaa0000,0xa0a0a0aaaaaaaaa,0xaaaa00000a0a0000,0xfafafafaf0f0f0f0,0xf5f5f0f0fffff0f0,0xfffff0f0f0f0f0f0,0xf0f0f0f0fffff0f0,0xf0f00000fafa,0xf0f000005050000,0xc0c0c0c8c8c8c8c,0xfffff0f0f5f5f0f0,0xc0c0c0c0eaeaeaea,0x3f3f00003f3f0000,0x3f3f3f3f00000000,0xffffffffc0c0c0c0,0xffff0000c0c00000,0x80808080aaaaaaaa,0xc0c00000ffff0000,0x3c3c3c3c3c3c3c3c,0x3f3f3f3f30303030,0xcfcfcfcfc0c0c0c0,0xffffc0c0c0c0c0c0,0xc0c0c0c0ffffc0c0,0xfcfc0000,0x3030000ffff0000,0xf0f0000,0xafafafafaaaaaaaa,0xc000c000c000c,0xfc00fc00000000,0xfc00fc,0xaaaa0000aaaa,0xffffffffffff0000,0xffa2ffa2ffa2ffa2,0xffffa2a2ffffa2a2,0xa2a20000a2a2,0x5d5d5d5d00000000,0xfffff0f0fffff0f0,0xc0c0000ffff0000,0xffffffff30303030,0xcfcfcfcf00000000,0xffffffff33330000,0xccccffff00000000,0xcccc0000ffff0000],[0xc0c0c0cffff0c0c,0xf3f3000000000000,0xfffffffff3f30000,0xf3f30000,0xaaaaaaaa08080808,0xffff000030300000,0x30300000ffff0000,0xffff303030303030,0x30303030ffff3030,0xf2f2fafaf2f2fafa,0xa8a8a0a0a8a8a0a0,0xfcfcf0f0fcfcf0f0,0xf0f0f0f0c0c0000,0x88880000aaaaaaaa,0xf3f3fffff0f0f0f0,0x3333ffff00000000,0xf0f0f0f03030000,0xfcfcfffff0f0f0f0,0xf3f3f0f033330000,0xccccffffc0c0f0f0,0x33330000f3f3f0f0,0x3f3f0f0f33330000,0xf2f2f2f2fafafafa,0xdddd000055550000,0xa8a8a8a8a0a0a0a0,0xfcfc0000f0f0,0x30300000f0f0000,0x8888aaaa0000aaaa,0xf3f3f0f0fffff0f0,0x33333333cccccccc,0xfcfcccccf0f00000,0x33333333f0f0f0f0,0xccccccccf0f0f0f0,0xf0f00000c0c0000,0xf0f0f0fcccccccc,0xf0f0f0f0cccccccc,0xa0a0a0a020202020,0xaaaa00002222,0xa0a0a0a0a8a8a8a8,0xf000f000fc00fc,0xf0f00000fcfc,0xf0f000003030000,0xaaaa8888aaaa,0xfffff0f0f3f3f0f0,0xf3f30000f0f00000,0xc0c00000f0f0000,0xf3f33333f0f00000,0xfff0ff00ff00ff00,0xaaaaaaaa0a0aaaaa,0xff00ff00fff0ff00,0xff03ff00ff03ff00,0xa0a0000aaaaaaaa,0xccccccccc0c0c0c0,0x3333333330303030,0xcccc0000c0c00000,0xcccc0c0ccccc,0x3333000030300000,0xff000000f00000,0xaaaaaaaafafafafa,0x8888888808080808,0x2222222202020202,0xaa00aa000a000a,0xc0c0c0c0cccccccc,0xffff0f0fffff0000],[0xcfcfcfcfcccccccc,0x5f5f000055550000,0x8080808088888888,0xffffa0a0ffffaaaa,0xffffccccffffcccc,0xcccc0000cccc,0xf0f0fafafafafafa,0xffffcccccccccccc,0xaaaaa0a0a0a0a0a0,0xff0000,0xf0f0f0f00000f0f0,0xa0a0a0a0aaaaa0a0,0xfcfcfcfcccccfcfc,0xc0c0c0ccccc0c0c,0xa0a0a0a0,0x808080808080808,0xf5f5f5f500000000,0x8888000088880000,0xcfcf0000cfcf0000,0x3030f0f03030f0f0,0xffffffffcccc0000,0xc0c0f0f0c0c0f0f0,0x30303030f0f0f0f0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f030303030,0xc0c0c0c0f0f0f0f0,0xf0f0000000000000,0xf0f00000,0xffffffff0f0f0000,0xf0f0ffff00000000,0xccccccccffffcccc,0xcccccccc0000cccc]]

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 5 15 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_d_2 : List (List Nat) := rdLv WT 10 1 0x4002
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 4369 65535 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_d_2 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (240,3,[0,1],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(240,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 4681 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10995706271387654296
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (240,3,[0,1],true) := mkSlice (w := 4) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(240,3,[0,1],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 3 5 1057 32767 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (170,3,[1,2],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(170,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 65 4095 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_3 : List (List Nat) := rdLv WT 10 1 0x2004003
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9262356915991249034
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 4095 4 12 68736258049 281474976710655 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 215613122155512574
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16918030148870662856
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12948046500200494
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 68736258049 281474976710655 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3381691970726276846
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 18300341342965825 1152921504606846975 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3093457196460944110
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9851774511022115000
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(61680,3,[3,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17213583384201326306
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(3855,3,[3,0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 18300341342965825 1152921504606846975 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 1 0 0 0x0) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 17220338886723170042
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 12 4 18764998447377 281474976710655 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_d_3 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 552262331160725418
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3084,3,[0,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3084,3,[0,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9919892494784039338
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (771,3,[0,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(771,3,[0,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,8,11,15],[0,2,4,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 11 0 0 0x0) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 776882790012029640
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 5 11 17600780175361 36028797018963967 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_d_3 : List (List Nat) := rdLv WT 10 2 0xc0200005400c02004044
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3 : 2 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (rdH 2 1 1 4 0 0 0xda) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 628261734531467448
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (255,3,[0,2,1],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(43690,3,[1,2,3],false),(255,3,[0,2,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 2047 5 11 17600780175361 36028797018963967 s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_d_3 : List (List Nat) := rdLv WT 10 2 0x80100007400c02004064
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (rdH 2 1 1 4 0 0 0xd9) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 2929636260306233512
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (43520,3,[1,2],false) := mkSlice (w := 9) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(43520,3,[1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2047 5 11 17600780175361 36028797018963967 s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 10 0 0 0x0) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 4539134736135503614
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (21760,3,[1,2],false) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(21760,3,[1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 12 4 18764998447377 281474976710655 s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4 : 1 = s20_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 9475718203972813696
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (43520,3,[1,2],true) := mkSlice (w := 9) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(43520,3,[1,2],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4095 4 12 68736258049 281474976710655 s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4 : 1 = s21_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12310777428973234904
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12336,3,[0,3],true) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12336,3,[0,3],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 8 0 0 0x0) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4 : 1 = s22_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 3386195639074172670
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 2 2 31 11 5 1162219258676257 36028797018963967 s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_d_3 : List (List Nat) := rdLv WT 10 2 0x80900400400c02020014
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3 : 2 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (rdH 2 1 1 4 0 0 0x169) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4 : 1 = s23_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 3380566053639302890
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (17476,3,[2,3],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_d_4 : List (List Nat) := rdLv WT 10 1 0x300809004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 1 0 0 0x0) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4 : 1 = s24_d_4.length := by decide +kernel
def s24_d_5 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (rdH 3 2 1 28 0 0 0x358d0000013) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5 : 1 = s24_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 11168534544238156542
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,3,[2,1,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (13056,3,[0,2],false) := mkSlice (w := 8) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (61440,3,[0,1],true) := mkSlice (w := 12) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,3,[2,1,3],false),(13056,3,[0,2],false),(61440,3,[0,1],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12,15],[0,8,10,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 31 11 5 1162219258676257 36028797018963967 s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_d_2 : List (List Nat) := rdLv WT 10 1 0x802c0a3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 3 2 1 0 0 0 0x0) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
set_option maxHeartbeats 0 in
theorem s25_n_2 : 1 = s25_d_2.length := by decide +kernel
def s25_d_3 : List (List Nat) := rdLv WT 10 11 0x40002c0a403c010000a400c0103014400c130000a400c010301240081100400400c100000a40080f0040040200e0000a400c080340a400c080300a4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 1) (nx := s25_x_2) (rdH 3 2 1 4 0 0 0x72d) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
set_option maxHeartbeats 0 in
theorem s25_n_3 : 11 = s25_d_3.length := by decide +kernel
def s25_d_4 : List (List Nat) := rdLv WT 10 16 0xc010000d0294030040002816500c01030000294030040002814500c020040c001403004000600a500c0204c01001403004000480a500c0204001001403008170040050080e00400400808038010014030080100016500c020540100140302000029003008080000a5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 11) (nx := s25_x_3) (rdH 3 2 4 51 0 0 0x1e9734fd730f1d4e6efc49d120ba042c54c) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4 : 16 = s25_d_4.length := by decide +kernel
def s25_d_5 : List (List Nat) := rdLv WT 10 9 0x300400029003008010000a500c1c00400400c020040006d403008010001a500c02004000614030080100012500c020040006540300808004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 16) (nx := s25_x_4) (rdH 3 2 4 221 0 0 0x1e05855004cbae9c70702d31f4600135804c2d301634cb0c4c00b184c58c98c2c113189863eac6630131ac6ad30586163531ac6015aa68a2c6058d6) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5 : 9 = s25_d_5.length := by decide +kernel
def s25_d_6 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 9) (nx := s25_x_5) (rdH 3 2 4 26 0 0 0x985a99ad1534ab) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6 : 1 = s25_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 3309070318616456684
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (43520,3,[1,2],false) := mkSlice (w := 9) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (13056,3,[0,2],true) := mkSlice (w := 8) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,3,[1,3,2],false),(61680,3,[0,1,3],false),(43520,3,[1,2],false),(13056,3,[0,2],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,8,10,11,13],[0,1,4,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 127 9 7 72624976668147841 (ofL [1152921504606846975,7]) s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_d_3 : List (List Nat) := rdLv WT 10 2 0x81e0741940081d05c014
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 4 2 1 1 0 0 0x1b) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3 : 2 = s26_d_3.length := by decide +kernel
def s26_d_4 : List (List Nat) := rdLv WT 10 10 0x8220040040082200400029421008010010030082000400500c0204001001402074010650030081700419500c1f008010654020740100100300817004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (rdH 4 2 1 30 0 0 0x37358698e639ae326464c61b) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4 : 10 = s26_d_4.length := by decide +kernel
def s26_d_5 : List (List Nat) := rdLv WT 10 9 0x30080100023500c0202401001403008010000a500c1c008010014030080100004500c0200400049403008010650030080100019500c02020014
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (rdH 4 2 4 222 0 0 0x98b36b4f69ac1b265a62c01b026306d61206cb1a6306c5ed66e6398db4d606663027b20c2658604f64180008d923004c73184f6cc64c34b1a6d800980dcdb) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 9 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := rdLv WT 10 1 0xc02004004
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 9) (nx := s26_x_5) (rdH 4 2 4 26 0 0 0x2209d812567b) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6 : 1 = s26_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 16927605898718408672
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
def s27_Z : List SliceD := [(50529027,3,[0,3,4],false),(21845,3,[1,3,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 4095 20 12 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_d_5 : List (List Nat) := rdLv WT 10 1 0x2400c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 10 0 0 0x2c06b) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5 : 1 = s27_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 624027446532439464
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (2863267840,3,[1,2,3],false) := mkSlice (w := 17) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (251662080,3,[4,0,1],true) := mkSlice (w := 8) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (858993459,5,[2,0,3,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(808464432,3,[0,3,4],false),(2852170240,3,[1,2,4],false),(2863267840,3,[1,2,3],false),(13107,3,[2,3,0],false),(251662080,3,[4,0,1],true),(858993459,5,[2,0,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,19,21,23,27],[0,1,2,4,6,9,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 6 6 262143 14 18 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_d_4 : List (List Nat) := rdLv WT 10 1 0x2400c02000255
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 6 3 1 1 0 0 0x0) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4 : 1 = s28_d_4.length := by decide +kernel
def s28_d_5 : List (List Nat) := rdLv WT 10 6 0xc020040009d40309802004005090030700200142400c01000045090030040004942400c02000195
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 1) (nx := s28_x_4) (rdH 6 3 1 64 0 0 0x8c02c4d180b461918438c0b0032c305a3060b0) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5 : 6 = s28_d_5.length := by decide +kernel
def s28_d_6 : List (List Nat) := rdLv WT 10 1 0x2400c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 6) (nx := s28_x_5) (rdH 6 3 3 48 0 0 0x5a996b61a6184600ac83098168363256) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6 : 1 = s28_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 622526578800437408
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (16711680,3,[1,2,0],true) := mkSlice (w := 16) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (252641280,4,[1,3,0],true) := mkSlice (w := 16) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (858993459,5,[0,2,4,3],false) := mkSlice (w := 0) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (4294901760,7,[3,2,1,0],true) := mkSlice (w := 16) s29_B s25_B s25_L (by decide +kernel)
def s29_Z : List SliceD := [(572662306,3,[2,4,3],false),(2852170240,3,[1,2,4],false),(3342387,3,[0,4,2],false),(16711680,3,[1,2,0],true),(2290649224,4,[2,3,4],false),(168430090,4,[1,3,4],false),(3435921408,4,[0,2,3],false),(252641280,4,[1,3,0],true),(858993459,5,[0,2,4,3],false),(2863311530,7,[1,2,3,4],false),(4294901760,7,[3,2,1,0],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,2)]),(4,[(0,1,2)]),(5,[]),(5,[(2,2,0)]),(5,[(2,2,1)]),(6,[]),(7,[]),(7,[(0,1,2)]),(8,[]),(8,[(0,0,1)]),(8,[(2,2,3)]),(9,[]),(9,[(0,0,2)]),(9,[(1,0,1)]),(9,[(1,1,2)]),(9,[(2,0,1)]),(9,[(2,0,1),(1,2,4)]),(9,[(2,0,1),(2,2,4)]),(9,[(2,0,1),(2,3,4)]),(9,[(2,0,2)]),(9,[(2,2,1)]),(9,[(2,2,1),(2,3,4)]),(10,[]),(10,[(0,0,2)]),(10,[(1,0,1)]),(10,[(1,0,1),(0,3,4)]),(10,[(1,1,2)]),(10,[(2,0,1)]),(10,[(2,2,0)]),(10,[(2,2,1)]),(10,[(2,2,1),(1,0,4)]),(10,[(2,2,1),(2,0,4)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,11,13,15,16,17,21,23,27],[0,1,2,3,4,6,8,9,10,12,14,18,19,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 37 37 4194303 10 22 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_d_3 : List (List Nat) := rdLv WT 10 14 0x98360d4004098010c43440c8010c4334098020c430400c320c43040a02b0082a400c1c0bc2a400c1c0b82a40b0020942340b8020942d40a42c00825400c1c0a02a40901c0ac2a40a4030a0254
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 37 6 1 0 0 0 0x0) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
set_option maxHeartbeats 0 in
theorem s29_n_3 : 14 = s29_d_3.length := by decide +kernel
def s29_d_4_0 : List (List Nat) := rdLv WT 10 48 0x260d80200030500c360c8000c142400c360d400509002004310cd4240980200431509003004310d142400c3200431509003008310c142410c0300831509003008100c54030a0020a838500c28008420e14240ac020a8385104280ac020014290a02b0080050a02b008001014030a0020003f5090370082a0e14030a0020042a500c280f8020014240ac020042a50b0030f40200142c070020002350702e008000b541c0f42e0080050a42c0700200142900c1c0b800509003070020f142400c1c0a83b5090030702a08d42c00c0209502c00c020942d509002094230b54030702e00825509029008250b542c008010002350b802004000b542400c1c0083150b003008000e142400c1c0a83850a403070280014240a41c0ac00500c2e0080109543a00c0209502400c390082550902900c250e14030a0020950240dc03008255
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_0 : LevelN true s29_T 4 s29_d_4_0 := levelStep_fast (nl := 14) (nx := s29_x_3) (rdH 37 6 4 46 0 0 0xafbe7901dfcf5d67ac72f1c79ed2e3d7a73edd1dabcf8669d52e3c06874390d) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_1 : List (List Nat) := rdLv WT 10 11 0x30b802004485098020042a0c14030bc020042a500c2e008010a940311c010004650e8030f80200142400c3e0e4005090031140200142400c0200444509836004000d14360c801000335
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_1 : LevelN true s29_T 4 s29_d_4_1 := levelStep_fast (nl := 14) (nx := s29_x_3) (rdH 37 6 4 4 14 0 0x7edf3df) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4 : List (List Nat) := (s29_d_4_0 ++ s29_d_4_1)
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := (LevelN_append s29_l_4_0 s29_l_4_1)
def s29_x_4 := toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4 : 59 = s29_d_4.length := by decide +kernel
def s29_d_5_0 : List (List Nat) := rdLv WT 10 48 0x90290ac0200038600c280ac020014240a437008000e182400c020042a0e182400c3e008000e18030a0020040013184100c280080100182900c28008010018030a0020004b500c280080100040600c28008010004a600c280080100049600c28008000654240a42b008010018240ac020040010182400c02004000fd82c00c1c0080050b003070020002d6090030f4020002d60901c0080008c2d60901c0f40200023600c1c0b8020014030702e0080008d8240a41c008000b58240a41c0f4020018240a4030700008d82400c1c0082a50902900c1c0082a609003008250b542400c1c0082508d8240a4030700209582c00c02004005090020040008c2d600c1c0b802004006090290f40200400609003070020042a60e8030700200142400c1c0e40200182400c1c0d80200182400c02000380b58240a403070000e180307028008005090030702b0080060903700c1c00800609003008010942360902900c02004256090030082501542400c02094385
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 59) (nx := s29_x_4) (rdH 37 6 6 273 0 0 0xc3c6e1340316c9ce90990191dde636f82dce233d80c530194c063f22b098062d9056032996c065b2980ca60996c0653006374d767adc4f11e0668729b5d0fec757e23296d5e1303b92cb653579bd0ec464ba1d86325c4725748ec46299fcde046914c233987c2352987c467311a3b0b88cae670164f2980597d413258bc4647019cc1300c1381983e0311a96c063b0190b8fc463704c2da0194c03c1596c7688c1301d299cc463b3982e2339894ce62988c734232987684694c1cd023) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := rdLv WT 10 48 0x3a00c020040016d83a00c020040018185f0e8030080100183a00c021780100183a00c020004b50e803008010005d60e803008010005c60e803008010000460e803008010001260e803008000654240e402004000cd824098390080100182400c020040016d82400c5a0080100182400c390080012d82400c020040016582400c020040016182400c390040001182400c390040004982400c390080006580315c02004005158030080114c00609003008550040060900300801000546090030080114c2a609003008001494240d802004000cd824098360080100182400c020040014582400c500080100182400c36004000d182400c360c80100182400c36008000c182410c030d80200182400c360080113d82400c020040013982400c02004315090030d8020043160900300801000316090030d801000046090030d80100012600c2e008000e142400c020a83850902900c020a838600c28008000e04c6104030a0020003860a4030a00200038600c28008000e04d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 59) (nx := s29_x_4) (rdH 37 6 6 138 36 0 0x982c06530194c0620cca603199cc0653018a600c367b0d84d9f42300c467300c0994c261584ca61302c1370e7bb3e3efe13afa11b571bba9eb47404e7e23018aa88ae45739808c03258132d84c9798e3ef71d91c067b9196d172e701c3c7e534065b) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := rdLv WT 10 24 0x30b802004001a58030b802004001a182e0080100040500c2e008010004060b802004000694030b8020040019d8030b8020040006582900c2e00801001824008010a833509026008010a942400c26008010a982400c020042a0c182400c02004660a982400c020042a19582400c020042a0ed82400c020042a19182400c020042a18d82400c020042a08d82400c020042a18982400c02004610a982400c0100046515803008010004b609003008010a84b6090030f802000056
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 59) (nx := s29_x_4) (rdH 37 6 6 52 54 0 0x5b42583604c096135792f7e0c60598c059cf0c6105a7d318ed2e98d0debf3fa7) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := (s29_d_5_0 ++ s29_d_5_1 ++ s29_d_5_2)
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append s29_l_5_0 s29_l_5_1) s29_l_5_2)
def s29_x_5 := toC16 s29_d_5
set_option maxHeartbeats 0 in
theorem s29_n_5 : 120 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := rdLv WT 10 48 0x240a403008010002370902900c0200400189c240a4030080118400709003008010a94240a403008010a98240a4030240100182400c020006f5090031b80200142400c020040012c0770902900c020040012dc2400c3e0080100182400c020004b01583a00c02004005090030e40200400609003008010006d6090030080114c0001dc240a4030080114c0070904300c0214c006090030d80200400609003008220040060906c00c02004006090030080008c3860902900c0200038600c28008000e142400c2b008000e18240dc03008000e18240a40300801000387090030080012c3860904300c0200038600c280080100142400c2b008010018240dc030080100182400c1c008000b582400c1c0f40200182400c1c0080008d8240a4030700200182400c1c00825509003008010002d6090030f40200400609003070020040008dc240a403070020040070900307002000056090030700214c00609003070000e142400c1c008000e182400c0200425509003008010006b60906a00c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 120) (nx := s29_x_5) (rdH 37 6 7 1419 0 0 0x1d82c132dc779ba5b1d82c23cbc060588c0793a0b14318ef3702c8c6e1e05c7e6bd672bc671d82cc64082c76482cc60b1e610163b40b5a729c460082c009802c06c2600000766b0b61b0130180ec00606c262306c02600000001da1b0988e470982c2364f0530181606c13053c1c231dabe057c0011813416b7c36051f1b84c0b0982caa1302c260806b018be53019201640690d603541b4260584c0b10d603118ae0d615c406aa6b004c02309a53098a61b004c160131d8262300c260b4360311a05a0341613058098164026fb80b2a0da1302ca09888d6031189e0d613c0623480d550d84c760361307613058098008c0613014c00ec0460b1d88c0058b6130ec261d84d2d84c2d8260ec263b00c0263b01301800b604c0140ecc796d5f0188c06bfade3b0fca0996d09a8996c02ec430196d7706b0196c0dc6b5d83580e462d82131dabe135984c06b30184d918002f09c6c5b0131d88c13406ab019560098d604e135584c46031183f01aa396c460580d170588c265316c26018ec8460193f2981302c4604c462d80984613011801304628265b4265344cb6806b0196c1ac061b94c4061324430196c86b0181b04260b118360098ec00bd0990184c1613058098160982c1302c760b0182c6b0261380058a60ef39cc708e13e04690298233bc766b15c7604603bc0298234df2fc133584f1d80118b6a16e3b09812e3b240b61d8ae119ac5b81d80b61d88cd62313d4b62dc807e02811e1d8004029923b00e0000118a63f82c2302c4711805a53058a61b00b098d60b0182c11801601b0131bc060b3583604c460261180982301904c760fa533584c16358466b098166b05a3b119ac466b0fc4682c1714c1300c03c08d299ac0a608cd63b35a3b02305302c030530466b1d9ad1d801185309800000466b0530130187601180c14c88c2614c761321d800e011a5335853126b02300a648ec0a620400000230d84c761300c1d80d84c1d84c1604c16031d806130584c1613058098161305826058030ec00b) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := rdLv WT 10 7 0xc2e008010014030b8020040008d82400c010002301d85600c02004005090030087100142400c021c00050902900c01000236
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 120) (nx := s29_x_5) (rdH 37 6 7 233 113 0 0x6c132df0e41b2d81320d84cb6db84cd71dc525a132586c812584c360996c0999ed3026530db87009b4c4b0098005e3e1300000b78b8172b8000001d80005b04c0b0180000760060a6007600461d800000460b09802c0988c1604c0b) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := (s29_d_6_0 ++ s29_d_6_1)
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append s29_l_6_0 s29_l_6_1)
def s29_x_6 := toC16 s29_d_6
set_option maxHeartbeats 0 in
theorem s29_n_6 : 55 = s29_d_6.length := by decide +kernel
def s29_d_7 : List (List Nat) := rdLv WT 10 14 0x90030080100023609003008010000760902900c02004006090030080900400609003008010004b609003008010000560904300c02004006090030080114c00609003008010000a609003008000e142400c02004000e182400c1c008005090030700200400609003008011c8006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 55) (nx := s29_x_6) (rdH 37 6 6 1070 0 0 0x1030996c1b69cc3dfc7613818360131db5c6f2384c00032c761360686ca6136d94c8184c3b09a6f0f7f3584c46131184cd61332c46131199613004005b9f817070000003b4b60ec16db2983b05a6c0769ac3b1182d118003b05bac162d94c01d602d8ef0ecbbfa9570ec3ac469ac1623059ad9b816ff33d5e671f8ec26d069b119360b119400009b00042d8761329876136580b60d804c011d9ac8ec460000001d84c014ca13029a4e014e0000118014c23099ac46131d8400046130042c260584c1006b018dc460300030c3580d858d65301b6ca61ac061182c76103580d86030463580c02984c16130584c6b029a0460b1d8260584c003dc27c00000001184c00e3284dc60041ac062f1180dc61b0a63580c23098ec206b0180045808c8b0188c6b01829801d80118ec4600000ec00a6108076930004622616c91d805181da44cb649ad26270fa8c3b35c4c530996c531d84c7684e26230b6108d6031d8270f8463b018000a3018ec6b01b131aca6036d94c108d6030461d80d46030463580c3ec14c88d2d8a648ec4ea30f80020498ec000420a648ec6b00530840508c760011a0c020000230000b60260301d88c2d85308403b519ac00000076) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
set_option maxHeartbeats 0 in
theorem s29_n_7 : 14 = s29_d_7.length := by decide +kernel
def s29_d_8 : List (List Nat) := rdLv WT 10 1 0x2400c02004005
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 14) (nx := s29_x_7) (rdH 37 6 4 42 0 0 0x550db55555000083) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_x_8 := toC16 s29_d_8
set_option maxHeartbeats 0 in
theorem s29_n_8 : 1 = s29_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def stop_T : Nat := 6655471430554287618
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (2314885530818453536,3,[3,4,5],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14355223815585792,3,[2,0,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3855,3,[3,0,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3472328295419215872,3,[3,4,0],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71776119061217280,3,[1,2,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12249977906276641280,4,[5,4,2,1],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,2,3],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1431655765,4,[2,3,1,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2863311530,4,[1,2,4,3],true) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (13889313184910721216,4,[3,4,0,5],false) := mkSlice (w := 6) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,0,4,5],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,4,[3,2,0,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395255531667456,4,[3,4,0,2],false) := mkSlice (w := 34) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (16711935,4,[4,2,0,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,2,0,4],false) := mkSlice (w := 40) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4294901760,4,[2,3,0,1],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (723401728380766730,5,[5,4,3,1],true) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297641735351828480,5,[5,2,3,1],true) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,3,2,4],false) := mkSlice (w := 33) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14355442858917939,5,[4,2,0,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (57421771435671756,5,[4,2,5,0],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14757170082422194176,5,[3,2,5,0],false) := mkSlice (w := 18) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4222189076152335,5,[4,1,5,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,3,0,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374686483949813760,5,[1,2,0,5],false) := mkSlice (w := 24) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294967295,6,[3,4,2,0,1],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (9838263505978427528,6,[3,4,2,5],false) := mkSlice (w := 3) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,3,4,0,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (47851476196393130,7,[5,2,1,4],true) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (71776119077928960,7,[1,2,5,0],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (71777214294589695,9,[4,1,2,5,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
def stop_Z : List SliceD := [(2314885530818453536,3,[3,4,5],false),(14355223815585792,3,[2,0,5],false),(3855,3,[3,0,1],false),(3472328295419215872,3,[3,4,0],false),(71776119061217280,3,[1,2,0],false),(12249977906276641280,4,[5,4,2,1],true),(187647121205930,4,[5,1,2,3],true),(1431655765,4,[2,3,1,4],false),(2863311530,4,[1,2,4,3],true),(13889313184910721216,4,[3,4,0,5],false),(3674993371882992384,4,[2,0,4,5],false),(56294136361779,4,[3,2,0,5],false),(858993459,4,[0,2,3,4],false),(14757395255531667456,4,[3,4,0,2],false),(16711935,4,[4,2,0,1],false),(18374966855136706560,4,[1,2,0,4],false),(4294901760,4,[2,3,0,1],false),(723401728380766730,5,[5,4,3,1],true),(12297641735351828480,5,[5,2,3,1],true),(12297829379609722880,5,[1,3,2,4],false),(14355442858917939,5,[4,2,0,5],false),(57421771435671756,5,[4,2,5,0],false),(14757170082422194176,5,[3,2,5,0],false),(4222189076152335,5,[4,1,5,0],false),(1085086035472220160,5,[1,3,0,5],false),(18374686483949813760,5,[1,2,0,5],false),(4294967295,6,[3,4,2,0,1],false),(9838263505978427528,6,[3,4,2,5],false),(3689348814741910323,7,[2,3,4,0,5],false),(47851476196393130,7,[5,2,1,4],true),(71776119077928960,7,[1,2,5,0],false),(71777214294589695,9,[4,1,2,5,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,1,2)]),(7,[]),(8,[]),(9,[]),(9,[(0,2,3)]),(10,[]),(11,[]),(11,[(2,2,3)]),(12,[]),(12,[(1,2,3)]),(13,[]),(14,[]),(14,[(2,2,3)]),(15,[]),(16,[]),(17,[]),(17,[(0,0,1)]),(17,[(0,1,3)]),(17,[(0,2,3)]),(17,[(2,0,1)]),(17,[(2,3,1)]),(17,[(2,3,2)]),(18,[]),(18,[(1,0,2)]),(18,[(1,1,3)]),(18,[(2,3,1)]),(19,[]),(19,[(1,0,2)]),(19,[(1,1,3)]),(19,[(2,0,2)]),(20,[]),(20,[(0,0,1)]),(20,[(0,2,3)]),(20,[(2,2,3)]),(21,[]),(21,[(0,0,1)]),(21,[(0,0,1),(0,0,2)]),(21,[(0,0,2)]),(21,[(0,0,3)]),(21,[(0,1,3)]),(21,[(0,2,3)]),(21,[(2,0,1)]),(21,[(2,0,2)]),(22,[]),(22,[(0,1,3)]),(22,[(0,1,3),(1,0,1)]),(22,[(0,2,3)]),(22,[(0,2,3),(1,0,2)]),(22,[(1,0,1)]),(22,[(1,0,1),(0,1,3)]),(22,[(1,0,2)]),(22,[(2,1,3)]),(22,[(2,2,3)]),(23,[]),(23,[(0,0,1)]),(23,[(0,0,2)]),(23,[(1,2,3)]),(23,[(2,1,0)]),(23,[(2,3,1)]),(23,[(2,3,1),(0,0,1)]),(23,[(2,3,2)]),(23,[(2,3,2),(0,0,2)]),(24,[]),(24,[(1,1,3)]),(24,[(2,0,1)]),(24,[(2,2,0)]),(24,[(2,2,3)]),(25,[]),(25,[(1,0,1)]),(25,[(2,0,1)]),(25,[(2,2,3)]),(26,[]),(27,[]),(27,[(0,1,2)]),(27,[(0,1,2),(0,1,3)]),(27,[(0,1,2),(1,0,4)]),(27,[(0,1,2),(2,0,4)]),(27,[(0,1,3)]),(27,[(0,1,3),(0,1,2)]),(27,[(0,2,3)]),(27,[(1,0,3)]),(27,[(1,2,3)]),(27,[(2,1,0)]),(27,[(2,1,2)]),(27,[(2,1,3)]),(27,[(2,2,0)]),(27,[(2,2,1)]),(27,[(2,2,3)]),(27,[(2,3,0)]),(27,[(2,3,1)]),(27,[(2,3,2)]),(28,[]),(28,[(0,0,2)]),(28,[(0,3,4)]),(28,[(1,1,2)]),(28,[(2,0,1)]),(28,[(2,0,2)]),(28,[(2,3,4)]),(28,[(2,3,4),(1,1,2)]),(29,[]),(29,[(0,0,1)]),(29,[(0,0,2)]),(29,[(0,0,3)]),(29,[(0,0,3),(1,0,1)]),(29,[(0,0,3),(1,1,2)]),(29,[(0,0,3),(2,0,1)]),(29,[(0,0,3),(2,2,1)]),(29,[(0,1,2)]),(29,[(0,1,3)]),(29,[(0,1,3),(1,1,2)]),(29,[(0,2,3)]),(29,[(1,0,1)]),(29,[(1,0,1),(0,0,3)]),(29,[(1,1,2)]),(29,[(1,1,2),(0,0,3)]),(29,[(1,1,2),(1,0,1)]),(29,[(1,1,2),(2,0,1)]),(29,[(1,1,2),(2,3,0)]),(29,[(1,1,3),(2,2,1)]),(29,[(2,0,1)]),(29,[(2,0,1),(0,0,3)]),(29,[(2,0,1),(1,1,2)]),(29,[(2,0,3)]),(29,[(2,1,0)]),(29,[(2,2,0)]),(29,[(2,2,1)]),(29,[(2,2,1),(0,0,3)]),(29,[(2,2,1),(1,0,1)]),(29,[(2,2,1),(1,0,4)]),(29,[(2,2,1),(2,0,1)]),(29,[(2,2,1),(2,0,4)]),(29,[(2,2,1),(2,3,0)]),(29,[(2,2,1),(2,3,4)]),(29,[(2,3,0)]),(29,[(2,3,0),(2,0,1)]),(29,[(2,3,1)]),(29,[(2,3,1),(1,1,2)]),(30,[]),(30,[(0,0,1)]),(30,[(0,0,2)]),(30,[(0,0,3)]),(30,[(0,1,2)]),(30,[(0,2,3)]),(30,[(0,2,3),(1,0,1)]),(30,[(0,2,3),(1,1,2)]),(30,[(0,2,3),(2,0,1)]),(30,[(0,2,3),(2,0,2)]),(30,[(1,0,1)]),(30,[(1,0,1),(2,0,1)]),(30,[(1,0,1),(2,3,2)]),(30,[(1,0,1),(2,4,2)]),(30,[(1,0,2)]),(30,[(1,1,2)]),(30,[(1,1,2),(1,0,1)]),(30,[(2,0,1)]),(30,[(2,0,1),(0,2,3)]),(30,[(2,0,1),(1,0,1)]),(30,[(2,0,1),(1,0,2)]),(30,[(2,0,1),(1,2,4)]),(30,[(2,0,1),(1,3,4)]),(30,[(2,0,1),(2,2,4)]),(30,[(2,0,1),(2,3,2)]),(30,[(2,0,1),(2,3,4)]),(30,[(2,0,2)]),(30,[(2,0,2),(0,2,3)]),(30,[(2,0,2),(1,0,1)]),(30,[(2,1,0)]),(30,[(2,1,2)]),(30,[(2,2,0)]),(30,[(2,2,1)]),(30,[(2,2,1),(1,0,1)]),(30,[(2,2,1),(2,3,4)]),(30,[(2,3,1)]),(30,[(2,3,2)]),(30,[(2,3,2),(0,0,2)]),(30,[(2,3,2),(1,0,1)]),(30,[(2,3,2),(2,0,1)]),(30,[(2,3,2),(2,2,1)]),(31,[]),(31,[(0,1,2)]),(31,[(0,1,3)]),(31,[(0,2,3)]),(31,[(0,2,3),(2,1,3)]),(31,[(1,1,2)]),(31,[(1,1,2),(0,0,5)]),(31,[(1,1,2),(0,1,3)]),(31,[(1,1,2),(0,3,5)]),(31,[(1,1,2),(1,2,3)]),(31,[(1,1,2),(2,1,2)]),(31,[(1,1,2),(2,1,3)]),(31,[(1,1,2),(2,3,2)]),(31,[(1,1,2),(2,5,3)]),(31,[(1,1,3)]),(31,[(1,2,3)]),(31,[(1,2,3),(0,0,5)]),(31,[(1,2,3),(1,1,2)]),(31,[(1,2,3),(2,1,2)]),(31,[(2,1,2)]),(31,[(2,1,2),(1,1,2)]),(31,[(2,1,2),(1,1,3)]),(31,[(2,1,2),(1,2,3)]),(31,[(2,1,2),(1,3,5)]),(31,[(2,1,2),(2,3,1)]),(31,[(2,1,2),(2,3,2)]),(31,[(2,1,2),(2,3,5)]),(31,[(2,1,2),(2,4,5)]),(31,[(2,1,3)]),(31,[(2,1,3),(1,1,2)]),(31,[(2,2,1)]),(31,[(2,2,3)]),(31,[(2,3,1)]),(31,[(2,3,1),(2,2,3)]),(31,[(2,3,2)]),(31,[(2,3,2),(1,1,2)]),(31,[(2,3,2),(1,1,5)]),(31,[(2,3,2),(2,1,2)]),(31,[(2,3,2),(2,1,3)]),(31,[(2,3,2),(2,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,9,10,11,12,13,14,15,17,20,21,22,23,25,26,27,28,29,30,31,42,43,44,45,46,47,50,51,52,54,58,59,60,62],[0,2,3,4,5,6,7,8,16,18,19,24,32,33,34,35,36,37,38,39,40,41,48,49,53,55,56,57,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 225 225 1073741823 34 30 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_3 : List (List Nat) := rdLv WT 10 12 0x1dc830088241dc740c88141dc740c88041f01c1f47b41f87f0707541f8740c80041e81c1f47841dc740c87541f01c1e47b41e81c1e47841dc760707541d032094734
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 225 8 1 2 0 0 0xb) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 12 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 10 48 0x771fc1c1d48651dc962407521947700c752548651f87a00c1c1d54770901c1d49451dc7a070751e1477070752447851dc241d4851e14771d0320008651dc1c0009321947a00c1c1f48651f87f0703200147a070002487851dc240707d1e14771fc1c0c87551dc7a1f01c1d54771f01c1d49151dc7c240752194771f01c1d48f500c1c0c8791ed47a070321e42d51dc1c20c3200147c070002347b50907c0708023547a1f01c1e50241f01c1e48e51dc740080021947a00c1c1e48651dc760700021947a070002347851dc24070791e1477230030707551dc1c1d4341e14030c8011e47b51e87c070011e548b090740080051dc241d00222947f0900222884509074008251cd41c0c800220735070740c8001cd47f070002187351fc1c0c8891cd47f07032094735070320008722141c1d0320008751fc1c0008721947709003214845
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 12) (nx := stop_x_3) (rdH 225 8 4 42 0 0 0x1f901632cdd397abd478f1f2e02cf88132e88c099701604c79750e1c1da6cc1d8b3) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 10 32 0x1e87c008012914770901c008a351dc241d002205477090740088051dc9000881289477090a11e42d51dc1c0088228147727c020009e51dc83008002794771d81c008825230030709d41dc740c800095477070322708851dc1c0c8812214771d0320007b51dc7f070322054771d0320008e51dc7f0703220147726c1c0c88051dc1c268320014771e81c00099500c1c0c87d1ed47a070321f42d51f01c000921ed4241f01c2009251e87c0707d40907c0707d2394771fc1c2608651fc1c25c0021947e1fc1c0008651dc900008625147a07097000785
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 12) (nx := stop_x_3) (rdH 225 8 4 33 8 0 0x68ebcfbf7d013000c3d7aecf9e80b8ebe388135e88c099f80b) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 80 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 10 48 0x1fc240088a0e07361fc24008000e0aa61fc24008002103860907a00c022288460901c008002207360901c1d0020007361fc1c240020007361fc1c008320007361fc24070000e07361fc24070022247361fc24070020947362301c008002987361d88c070020007361d824070020007361fc1c0c8001cd4771fc1c0c8001cd8760080121cb151fc1c0c8010008760907c2c0010008760901c0080021c8860901c1d0020008761fc1c0c80021d476008012bc7351dc24070ae0080062b477090032a43861dc24000850e0ac61dc2400c7521438622c770900300085609003008012ac7361dc2400c850e07361dc2400ca90e0aa61dc2400ca921038609003008012a0a761dc241041c0000461dc7f070320000461dc8c07000010a661dc762301c0000461dc760901c000046230030708701148c00c1c0487352300200487064a661d88c0080121c1961d8240080121c1961fc020c80121c1961e87c0080121c1961fc2407c020048761dc2400c02004a561dc241d002000066
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 103 0 0 0x15c574470fc4f0776ec04c1d85e84e04c1d80983b0135110768004c07c17366a204cd980760130460130231c61661cc2587301c59a12c0004c003013000c04c018098030d991b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 10 48 0x770901c008751e18771fc24070022f182400c02004791ed8241e802004790b58772309f00801001877230830080100187709083008010018770907c070011f58770907c070bb51dc740083200400600c32004002347b61e8030703200479609003008011f48e61dc24008011f42d61dc7c008010007b61e87c070010008d61dc241f01c0047961dcb2070320014770907c070b00018771fc24070022e58770907c070022e5877090ba070022e58771fc1c0a00051dc241d0020003861dc2400c022043861dc240dc0307079623003070b800148b1fc24070020018771fc2407002229877230030708a52dc241e8030708a61dc241f01c229477090b60700222987f09002000b51cd87f090b4008001cd8241d002004001cd876008012cc7351fc32004000287361fc1c0c8010007361fc020c8012247362c824070020007361fc020c8000e07361fc24008890e073623002000382987361d88c008000e07361d824008000e07361fc28008000e07361e841008000e0736
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 82 11 0 0x119626c358ee1cc09a430d690c3580b41672c7746f02637a39602602c0ec0989b0d639601672c0ec338be026000690358001a430d690c3580b41602608c0260460bc1dad980983b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 10 48 0x7700c1c0c87524587709096070321d587700c900c875219877090321d4860b58770907c0707521987700c1c0c87523d8770901c0c8751e187707074008320018771fc1c0c8002f9877070020c800221803070320008d1ed82400c1c0c88023587a070320008d0b587a00c1c0c879509003070321e48e61dc24070321e42d61dc760703200147700c1c0c8002798b700c1c0c8001ed8b709003070322018772301c0c8000b58b71e81c0c8000b58772f41c0c8005090030700220092609003070021f48e61dc24070021f42d61dc7c070020007b61dc241f01c0088061e87c070002354241f01c0008d2398770907c0707951dc7f070020008661dc03008002187b61dc2400c022008661dc7a008002182d61e803070002348661dc2400c1c1e48661dc8c00c1c0008662dc7a00c1c0008661dc7a070020007861dc24070002347861dc90008002187861dc1c000342187862dc77090030707561dc242581c0087561dc03240021d48661dc24008752182d61dc03070750d0866
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 123 16 0 0x200cd180b3dd09901690cef00b46d8fe32caf4c6679ce639be4b881337d1180985fa2314e2dc09a47a5b404d2d89f00ec0984b600602600c0980319e31c40992e7ccbf1760b722204d2581323d0da634099318034c65392e64d11e84381325d4058fe78d42602c7f) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 10 48 0x1dc24070321f42d62fc03070320007b62fc2400c1c0c88062fc7a070320002d61dc7c070320007b61dc241f01c0c88061e87c070002494241f01c000922398770907c070c30018770907c0707d51dc7f070002194771fc7a0700021987a00c1c25c00219877090c207000219877304030700021987e1e803070002198770901c0008625187e1dc03240002198771e81c000861e1877240002187851dc24070970007861dc7a00c1c1d48661dc032407521947700c1c1d4912198770909607075219877090031d48521987e1dc2400c1c1d58770901c1d47851dc7f070320008661dc030c8002187b61dc2400c322008661dc7a0c8002182d61e803070002488661dc2400c1c1f48662fc7a00c1c0008661dc7a1f01c0008661dc7c24000219477090030703230187e1e803070320018770c8002188f0b58771f01c0008623d8771e81c0c8001e18770901c000921e187724032000861e1877070320008f1e18771e803070321d58bf1dc2400c1c1d58770907c070755
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 168 32 0 0x51738e4b6df881347cf9b6e0ec35e4404c86d02692c09a2e86c09a4b1cb0dc0f03b67d9700b0135fd402d87026acec7abe98755c059f3015672ae02d775bc8180583b01600d6f53d016a8e2cd48e1a02d1c601682c05a9b01698d49f02693a5b2668783b26300698e8da5e8f99348b81327cf981341c02cf70768c98059de8ad1f4b6a54d21d0721d21a82c34602d059fe90d059a30b3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 10 48 0x771d88c070002f98cf00c1c00800279877070020009e281877070020009e33987700c1c0088227987707002000a62798771d81c0080027987723003070022098773348c0700200187723003070cc51dc7607002000b161dc24070830080061dc2400c1c0088262dc2400c1c0088161dc8c07002000a061dccb2301c0080061dc8c00c1c1e548c00c1c000ca52dc2400c1c2754b709003070c951dc1c1d0320014771fc1c1d032001877070320009351dc7f070320009361dc7f070320008961dc7f070320002561dc7a070740c80061dc1c0c8001ec8861dc03070322047b61dc7f070320007b61dc7a00c1c0c88161dc7f070320008e61dc9b0703200147726c1c0c8002398771e8030703220187700c1c0c8800cd8770901c0c88032187731c03070322018773181c0c80051dc1c0c8002214771e81c0c8002218773147a070320018773101c0c8000b580307032000921ed82400c1c0c88024987a07032000920b587a00c1c0c87d509003070321f48e6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 170 58 0 0x12dc9f1fc8ea81346e9f301300060131ae96c0130001804c22f0060404c000037fce592d9cb4fc999ae1f82e72e274b69b81d81379c99896c2f42741e1cb85d83cd5a8e5c0e5ff7dc1d8e58099cb0bde0ed472c04ce581d81339698c4707c96ce5892d9cb5c775dbf73d1f1026e7a230131b74464bcd7813) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 10 48 0x1dc030080136c3361dc240080136cc861e87c00801000dd61dc241f002004a461e87c00801000dc61dc241f002004db61dc76008000e0b161fc24008000e0da61fc240088a0e0aa61dc2400c1f1d43861dc2400c1f2288661dc2400c02228d961dc7f00801228d861dc241d0020002561dc24070022708861dc03070022043361dc0307002204d761dc2407002204d661dc243541c0088161dc24070022048861dc2407002204a261dc241d0020007b61dc2407002204d461dc7f0901c00881626c24070020007361dc241d0020008e61dc9b0901c008d361dc7f0901c008806090d200c1c0088061dc2400ca10088061dc243441c0088061dc9b0901c0088063181c240020007361dc90008001ec8861dc03240022047b6090c60700200073609003070022048d609003070802340761dc2400c1c008d0609003070021e47b60907a070021e42d60907a0703d008796090030707901c8e61dc24070790b40761dc2400c1c2847960907a0a4030707961dc8c0709f0080061dc8c07083008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 45 74 0 0x3773fa68c399a30262b8b30071389f0fcef0bcdef0e5f60f9bd81cffcce99df75ef20ec099ce6fa2395d02692e478fcd7) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := rdLv WT 10 9 0x1dc7600801000e1623003008012754771fc323800051e87c008011e547a1f0020047d51e87c00801000df61e803008012903361dc2437802004a461e80300832004a46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 80) (nx := stop_x_4) (rdH 225 8 7 34 80 0 0x2301322f0030131cb01304602fc37836e04c398833473f99b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5 ++ stop_d_5_6)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 297 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 10 48 0x2300300801048736090033cc010487362dc2400c1c04873609003008011e4ea61dc2400c021e43861dc2400c1c0087961dc7f09002000f261dc8c00c02000f261dc2400c021e4f261dc7f090020400061dc8c00c020400061dc2400c020407961dc7f090023c400065c2400c0200479064ea71dc8c0080100019299c771d88c008010001971dc760900200400065c771fc020c8010001971dc7a1f00200400065c7709003008f00643871dc7f09002000190e1c7f090020048706582400c023bc0121c197230030080121c1960908c00c0200487065c7a00c020c80121c1971dc241f00200487065c77090033b8020048770900300887064383a9c2400c02004e50648d71dc2400c02004af3b5cb7090030080138c19709003008013b019609003008013ac193a9c7700ce9008010018e81dc2400c022bc3873a07709003008012a5c77090030080139d8771fc2407c020040071dc243981f00801001c241e80307c020048771dc2400c1f00801395c770900307c02004e471dc2400c1f0080138dc770900307c012a58770900307c020044971dc7f0901c00800019c771fc2438802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 242 0 0 0x9808e006001300604c0180004c0181300620130001802600c04c018130060026001809800180130030098430260c60260c602600006026001802610c02600300980061ec0fc0dc05e1ace581380f8a302600c1987b0566cc09c4d83d9b302180b82b021a800c45823000606ca00c07cd5a18cd58858034163ac0b3096043013000c10c00c1181304604ce581339602e10c099bb0c69ab0066ac859ab3b690cd5a41640c0b30860b33362cd0d608c1ac09863) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 10 48 0x8c00c02004af1cd82400cb0008012bc7371dc2400c023dc381cdc7709003008af0e0aa71dc2400c022bc840e1c7709003008012bc8471dc2400c1c3f40061dc2400cfc0003861dc243ec020003861dc243ec1c0080061dc243ec1c00801001c77090033e8000e187709003008012e4a971dc2400c02004002adc8b1dc2400c002a43871dc2400c8a2a43861dc2400c002143861dc2400c01228a9609003008012a4a71cdc77090032a4381cd87709003004a90e07371dc2400c02004a861dc2400cf92283861dc7f0083200400011c772300200400010a671dc762300200400011c771d824008010000471dcb20900200400011c7700cf8008010018771fc24008000e00471dc241040200038011c7709041008010000471dc7f0901c00800011c7723003070000118770908c00c1c0000472dc241e80307000011c7f090020048701188c00c020048701182400cf3004870118b7090030708701187709003008f70e00470907a00c02000383d9c241e80307002000f671dcf500c020003861dcf500c1c0080061dc7f3d0020040061dc8c00c1c0001261fc2400801048736
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 363 9 0 0x10230004c0230e63ac04c11e02c21c3980b04602c04c003009800030260634b604d2da02618c098ab0260ac49863000c2181b00622c0586b09f01301611e2cc29c3590308f400c01661ac78c25c59a2b0069e345986b404c78c3582cc3581306b206006005987341fc5980990d8132060261cc0990b302640c04d4398133a602643604c758804c12c00306f0263cc19c0be0130460ae01304602602c0134660eea02672d4000c13c09803013003009800c4000098086056366009809e006009800600026006201300018026000602c7d80b17664c0003013006004c19804c00304702600c026003004c006004c4980260043) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 10 48 0x7f0907a070020007371dc7f0901c008001cdc2400c1c008ef00073723003070020007360908c00c1c008001cdc7a00c1c0c8001cd8771e803070320007371fc24008011c8001cdc774247c00801001877424030703200187742403070320007371dcfe00c0242001001c241e80341c020003870907a00c1c41c02001c7f0901c00801000877230020040021ca661d88c008010008761d88c00c020040021dd0623003008010008772304300c020040021dc8c00c02004872c5876090020040021d87f008320040021d87a1f0020040021d8241f0020040021ca77090030080121d0529dc2400c02410010008772c82400801000876090032c0320040021dc2400cb00040021c07700d03008010008761fc240080021c386230030080021c3860900300887228383a9c77090030090222982400c0200487228ea71fc240700200087623003070020008761e803070320008761dcfe00d0100801001c773f803008010010071dc7600801000af61dcfe00c02004002cdc773f80300801000ff72b47709003008af0e1c77090b6008000e187709003008f72298773f80300801000497
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 399 26 0 0x3b0838131400303b003013004700303600c04d03b009883bb661458076aac1d80994580ec698c981d88098d3716000992d85160026aac0ecc98bb0262ec0982b1262ac0987b87b06cc00980fc198230134bb00261fe06601301b83301304604e5d81023004c0030460cc04c15801305602602f05602608c006b900980270330004c03e0cc0131bb06604c1de06600c004cd982b04604d00300098001802685607b02601ec026001813000612307b2460060f600180d8031235966035c04c3d8131b3026796013000c04c01809804f003004c018409cb30a2c0135560133560ec04c19301d81301606781305600986b0560260ac02608c0980585f81301ac8186b0030d60063ec81801823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 10 48 0x2dc77090030708a61dc2400c1c2283461dc2400c1c0c88a61dc2400c1c2280761dc240a4030708a61dc2400c1c0088a441c7709003070022284971dc2400c1c0088a43dc7723003008000e187f09002004002f87371fc240090e004001cdc7f09002004004347371fc24008013c4001cdc7f09002004000287371fc2407002004001cdc7f09002004891cd82400c023bc011e473723002004002987361d88c0080100073623003008012cc7361d82400801000736090bd008010007361fc020c8010007361dc7f00832004001cdc7a1f002004001cd87700c02430010003371dcfe00c0243001001c2400c02410010007372c82400801000736090032c032004001cdc241f0020050b00073700d0300801000736090033cc32004001cdc7f09002000381cd87f0907a008000e07371dc7f09002000381cdc2400c023bc000e073723003008000e07360908c00c02000381cdc7a00c28008000e07370900300800428381cdc7709041008000e07370907a00c02228381cdc241e803008000e0aa70907a00c02000840e1c77090030088a21187f09002004000e07371fc2407002000736
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 397 37 0 0x36200c3581b431800003001b0d600c18c0033360d6066c06c0d643186b00b000c5cc3192b00301b0d618c00c02c00c0d80306b2560630000606c598031663364ad16600c5980316600c598030130000c198230860ad404c75dbd90460cc73c4fc1584304638e35e26e0560098046034e24e009804604c02306633e23e0460ef819809811813081180026002306632e22e0118678130560260460260018009819823236e21e28e80cd0041c0981185d80985180983314617637602612600c1183369681180130a300601980180098030276ed856802631f6edbd89f8bfb8b05dc5bc28098001809801a02680318707600d02602d1675059c0db12c0d800c06c00189f83304610c15823096a56cc43c1dab8b796809b7b4013) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 10 48 0x7709002004002482d71dc2400c0230c01001c7709003070020047d71dc7a1f01c00801001c771f090008010018770907c070010008d71dc7f0901c0080029dc770907c07002000a771dc2400c1c00904001c772c82407002001877458030703200187709003070b00c80071dc2400c1c2c00001dc770907a00c1c008b971dc2400c1c008b9449c7709003070022e43371dc2400c1c2e43461dc2400c1c0c8b961dc2400c1c008322e5c7709003070022e40771dc2400c1c008b93fdc7709003070022e51571dc03071030080061dc7c070321980061dc7f0901c0003861dc7a00c1c0a00061dc241041c0a00061dc7f0901c008000e1c7709003008000e07b71dd140900307002001c7709003008800e18770907a008000e02d71dc2400c1c1e43861dc240dc0307000235c7709003071130e187723003070000e18b70907a00c1c0003871dc241f01c0003862dc2400c1c2e000622c241e80307002001c8b090030700200112722c770900307032001c77090410700200187700c1c0a0000d18770907a00c1c0088a71dc2400c1c0088a449c7709003070022283371dc2400c1c229116
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 400 67 0 0x52e00c09a15604d1261ec098a34098a33e650e3761ac004d0c604d1261ac99de581345626f25f16604c39609dc04c0586fc08134b60c9802602c0ec09803405895a0d600186b0061ab06b035603580580325680b12b400c04c01804c01804c0031bb01326604cdd80266ed15807604c3961ac4fc3d8319278130630130318204c3180c9800999303b00980b0376026002c0980b02618d46604ce586b11381339643ef2c3580b00618c059006026001b0c652c0d87b0006c09846e0803604c00d8358001917813003013042e00180b009907a2b0d68ac3580b3c6013031840e2cc0c6201300018026001a1ec3599306b0f60266ec098f1802654c0980b03b813003013006009803063000601600c95a41e1ac5980316600c3583180360061ac0d831806c9ec0181b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 10 48 0x7709003070021d48671dc241d0020040061dc7f0901c008f1001c7709003008012058771fc24070020011e71dc241e803070022f1c7747403240020040071dc03240020051c61dcc6240020040061dcc600c9000801001c771fc900080100182400c02004002347b709003008012008d61dd1b00c9000801001c241e802004002342d71dc24008ef004000b5c241e8030700200479709003008011e48e61dc03008011e51a61dc03240020047961dc24008011e42d61dc2400c02004790b5c7709003070011e40771dc03240020051361dc240080144c2d61dc8c0700200400299c771d88c070020040071dc760901c00801001c7723002004000b58770908c008010002d72dc241e802004000b5c77090030080132587709003071190d18771fc1c0c80100187700c32004001ed87709003070320047d71dc241f01c00400249c770907c070004619171dc2400c1c0c80071dc2400c1c0c8bb61dc7f070020c801001c7700c020c8010007b71dc2400c020c801201c771e8020c8010002d71e8030703200400235c7709003070320047972dc7a00c1c0c801001c2400c02004002488e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 329 84 0 0x501699b5058b301600ce595b824c48e72c79c499cb0070461ac08c2182323f35602189306b0265eef2c95a1ac00013066001306604cabcbbc2180019932e715604d1738932a70f6001813006c00600ab006009806d000614c018131260060098006c4580b06b441181ac82306b0c60018118030a604664c01b043000c02600c18c0031cb06b3961ac0986b39604ce586b3961ac098073c3dc359cb07601ac0980d62ab008c05803008c398ab2c70261ec35809a8ac35a2b0d602cf1804c0c615f8b303199306b0f666c1ac0cd80d81ac8630d6016001a536858130d604cabc1194786b3264a600610c08c519ab03622c019934a628d2871932a745593f8018118c994f843) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 10 48 0x1dc7a00c1c0c800219c77090030c8002188e71dc03240320008661dc240c8002182d61dc2400c1c00092219cbf1dc2400c1c0008671dc241f01c0008661dc2400c1c0c800485c7e1dc2400c1c0c80071dc03070320008623dc770901c0c8001e18770901c0c8002187871dc2400c1c0c87561dc2400c1c0c875219c771fc1c0083200187700c1c008320007b71dc2400c1c00832201c771e81c008320002d71dc1c008320002d481c7a00c1c0c80023582400c1c0c8002348e71dc24070320008d0b5c7709003070321e587723003070320018b71e803070320018b709003070320008e72dc770901c0c8000b5c7707032000340b587700c1c0c80047d82400c1c008002488e71dc2407002000920b5c77090030700230c0071dc2400c1c0087d61dc8c00c1c0080061dc7a1f01c0080061dc241f01c00800239c771f01c240020018770907c070002358771e803070020008671dc2400c0200086239c7700c900080021987709002000860b587709003070002348672dc770900307000219c7700c1c000342198770901c008001e18770901c008002187871dc2400c1c008756
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 706 99 0 0x1193409a839f34ff4ef0066af46d39c09a679fb8034b73e692e0ec09805a2cc013326009d1b09be7ac00764a73d604c058130163268de0ec993071931c64d19c71931805d1b3c654c3c602d02602c0180b459a579930166ae802691e8ad3c611bb00b0f18598099158134bf3c602cf180b121c8be16604cc9a2ccc981352d9e302664d00b527c99a2b80345632646ed3c66ecf180b0e33c64b61e325b1c602d32f376a278e33c654cf199b505819b16699b0a0b16601699b41682cccd9460e02d336a82c59a1ba009a4b604c35804e859c3814702606f07604d0bcfbc359d79bf813437109cf9c78e06cbd9d39bba0f9eb8019b7a68e98d01801881341f3e60261cf9f31b3813064c04d05c5d839740f026a00d01c7199f880990da04d2581350d809803071e86c6be04c00c10267cd0267be7cc0980d5c03b00263268133d73e604c1a785d802699353c600cf181b0061930063c623b00180980302600c04c0189f30030130019dfa64cedc01804c86d02692c09a86c02621b0f6013000c0130006004c6ed02668e7cce7c0098f98130d605d8e5c09a2b137a2cc6ec04d15804ca98130d602618610133c6409a2b02667e78c5980133c626f0268b3009a32681336f3e66ce69e03600cd1c04c02d16600999300983d6004c0c30763373d604c05801819318b8c3264c0719930060c99878e326315301629602d02600c05a2cccfcc980b5004cc9c0060360064560019979e301330700301600646ed3c66ecf180b0e31e3096c7180b537678c0597f8e33c652d05819b16699b10580580333682d05999b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 10 48 0x2dc03070904900062dc24071240002d62dc2400c1c000ca61dc8c00c1c4900061dc2400c1c000ca61dc2400c023252361dc03240020012361dc240080048c2d62dc2400c1c0012361dc2400c1c008c961dc2400c1c2003461dc242f41c0003461dc2400c1c3303461dc03070ef0003461dc2400c1c1e43461dc8c00c1c0003461dc242f41c0080061dc2400c1c008cc61dc7f070320014771fc7a0703200187700c1c0c8001ed8771e803070320007b71dc7a00c1c0c800239c7731c030703200187731c03070320008e71dc2400c1c0c88061dc2400c1c0c880239c7700c1c488320018771e81c0c8000b5877070320002d48187a00c1c0c80024982400c1c0c8002488e71dc2407032000920b5c7709003070c30c80071dc2400c1c0c87d62fc7a00c1c0c80062fc2400c1c0c800239cbf1dc24070320002d71dc7a1f01c0c80061dc241f01c0c800239c771f01c240320018770907c070002498771e8030700021987700c900008651dc2400c1c25c00219c7e1dc2400c1c0008671dc24070002187861dc2400c1c1d4866
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 810 164 0 0xc02600c026006001b3c603600c3c62026000600988030009800d802601b02606c026003601301b01300b30360098000d8a5800060026dce00c00806c2cc06c0b303606ac036000c79e04c00060130034960000345600c0098001804c00d258030098001a2b0026000030f3c098000300260060267cd2d8133439cb02672d91d2d9cb5004d47fe96c09ad7d0b51f08788383b0d70260ed2d907672c80ec0267cc098c7e9a5ce580169c00ec09864c09993313afbceb5df28b955832604d91ca758099fb803545ceb404c64d8fcf9a0ed19366f07608134b60326002664c0ec09a326cae0eca06ad87d7bc06d5d7287a6ac598326013296c09993002664c03b0260326c2ebce00cf7cc9a839458ada94b625bcd332698cc992d95352dcd332696c019531931026c2e7cc04c5cf3e64ff0260c9809b0783b0b8ec0e04d4c98035ff1c695e00cc9adf80b101321b409a4b026a1b00985b74364f70134960098c9a04d79cf981309de076009a64cf7d3c607fe04cf98dda04d2dcf9ae7801307cc9ce01d971c09a2b2dfa2cc6ec0266ed15804ca98134df37601d8404c1e3409a2b02695e78c598004cf190268b300982d1b00a2c0ed67d61c0580356f9b6026aaeaaca3602c032602c0a0c1d80b0c980995dc05959c9b602c32602d53c5060ec05a04c0d8957ca80b54bc88dd871a002cf180b527526002c78c040584336402d45990400b05980b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 10 48 0x7746c03070900080070907a070020008d0b5c770901c008ef0002d71dc2400c1c008004adc7709003070020012a709003070021e4ea60907a00c1c00879609003070021e48e609003071290087961dc03070021e51a61dc03070900087961dc24070021e42d61dc2400c1c008790b5c770901c0f4021e5877090030707901d8770902900c1c1e587709003070021e52870900307002000793a9c241e803070020007971dc2446c03070021e5c77090030707944587700d272400200187709127008000b587700c1c2400244d8770901c009130b58772301c008002998771d88c070020018771d88c00c1c0080071dc03070020009e61dc8c00c1c00800279c7723003070020002d71dc8c0703d0080061dc8c00c1c0011f61dc8c00c1c008002c5c7723003070020004071dc760901c0080061dc2400c1c00800279c770900307002000b172dc2400c1c008001edcb709003070020012672dc2400c1c0088061dd2500c1c0080061dc8c070020002d61dc242301c008000b5cb70907a070020002d71dc8c00c1c0008d62dc77090030707962dc8c00c1c490006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 546 223 0 0x20f9937bf00664c0980d80302680302600d804c06c04c06c004d25809a4b27bf7b7105c009bcb87b026040f7af000604c006c001809803004c0006c01a4b00324b03600c24b000602600c01300300990036203800643600de9d0dbd3801813036800343606c00d0d80321b006204d2581350d802600c813206c01809925809800062ec09801809800d804c43606c0098001852c01b02601b009801b3c606c3c6eae013035849c0ce02643e60267cce1eba7841ff80986b08f9cbc0be04cf98031f3001b000340da8099fb9006a04c019fb813036e1e7cc0990067cc00cf9a00cf980d8033e6000602600068ac02604018402600c04c4b6a33009a5b07fe02618c22e04d19815c04c019fb8130064b652c09a00c1f78809800f9c00c44c01300019158026000600d8f7c000d47cc019ef92d94b3267ae78c013000180261bfc0180400980001801300036f7004c018130) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 10 48 0x1dc242d8020048a61dc24070740080061dc7f0901c1d002001c771fc2407002000be71dc7f0901c00800225c771fc24070020002571dc241e81c1d002001c770901c008001ec8871dc2400c1c0088161dc2400c1c008811edc771fc24070020007b71dc241e80307002205c771fc24070020012671dc7f0901c00800239c7726c240700200187726c24070020008e71dc241e80307002201c7709003070022011271dc2400c1c008800cdc7709003070022000771dc2400c1c008804cdc7709003070022013271dc2400c1c008804c5c77090c700c1c0088071dc244c00307002201c7747403070900080071dc03070900091c61dcc6070900080061dcc600c1c24002001c774bc03070900080071dc03070900091961dc034b8900080061dc7f070900080061dc03240020007b61dc2400c1c0091c61dc243181c0080061dc24070020008861dc241e81c00800221c77314241e81c0080071dc24070024b42d61dc7a070020002d481c77090c4070020002d71dc24070024b02d60900307002000f0235c2400c1c008002347b709003070020008d499c2400c1c0008d01c8e709003070022008d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 291 250 0 0x18c7fc10e0dc3964b636f911c48e2ae1be72e25d2db6ba1f81335f89bad6e25e85739652cd5efeed4e3970cec2b94b40fbee2e08fd2bf7b4f8d5a803409b4b8e594b39708ef2d5a3c1d81341bb43c13bcb0e5867f0130c6409acef00e97b59bd99df5d03697b48981b00648cbdacae01b02601b009872c0986b0c9e204d2d899800c01300300980300d8000981b0261cb0261ac04d34c14f0009aa3026326ceb026003551803600981b0260e58c9e02618c813064739686e0c62be1ce72cb19cb12db1f94b396c6e0364b60362f606e69b1780192d825604d0bdf1d7af7d70213a0032260) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 10 48 0x2400c0222838448aa7090030088a440383a9d36090030088a4403871dc2400c02244382a9c7709003008490e0aa72b47709003008490e1c77090b60088a0e1877090035108a0e187709003008490e14371dc03508022283861dc24504022283861dc2400c1f22838361c770900307c021243871dc2400c023c08a0e1c7709003008005003871dc7f090020008a0e1c77090030088a0e12671dc2400c02000384fdc77090b6008002283871dc7f090024f43861dc2400c024f83861dc8c00c024f43862dc241e8030093d0e1c770903700c020047971dc2400c022903864f0770907c008000e1c8c00cb80080100188b1fc24008010018771fc28008010018771e8410080100187709003008014ed87709003008014e98771fc24008012298773f87a00c020048a71dc03008012293961dc8c00c020048a62dc241e80300801229c771e80300801228d874e02400c020048a64dc2400c020048a61dc2400c020047561dc241f0020048a60900300801229103a9d3609003008012291071dc2400c02004912a9c2400c020048a4d593409003008012298773f80300801228497
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 231 275 0 0x112c9180324611e02c2fc7fc31c5b0c60018fb0160000ca2cccd90312317f0f62ee04e1580362dd330d70ac3d80c6dec31b8b0c606c3d800018358000602c46e06c3d80068ac1ac004c22f000c1186b026031913821801278130c60cc00260d60260cc09800b336086001c4f86b03190f808602c00300580306b085c000c05907a06c02c2cc10c06c0b300b0b30010d2186b081c598630b324600300b0000c05903) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 10 48 0x771d88c008000e18771d88c00c020003871dc8c00c02000382c5c7723003008000e04071dc8c0dc03008000e1c771d824008000e187709003008000e0b172dc2400c0200038499cb74502400c020003871dc2400c003283861dc242f4020003861dc2400c023303861dc7f008320003861dc2400c021f43861dc7a1f0020003861fc242e0020003861dc2400c02001500e1c8c00cb8008000e18241e803008000e0da71dc2400c020003853dc8b1fc24008000e188b23003008000e188b1dc241f00200038722c770900351402001c771fc28008000e1877090030094e0e187709003008005383871dc24534020003861dc24530020003861dc2400c020003852dc771e841008000e187709041008000e14a71dc2410402001490e1c7709041008005203871dc2400c02229400e1c771fc240088a0e1877090030088a0e13f71dc2400c0251c3861dc2400c023243861dc2400c02228c90e1c77090030088a48d877230030088a0e18b70907a00c022283871dc2400d270088a61dc241f0022283861dc2400c0222838519c7709003514022298241e8030088a0e0aa7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 300 279 0 0x99f3033e04e33c0358130359f3402618c0cb81346604c0630260630003600000180db81306b9a604c35cd301ac04c86c0981ec01305d81306b02606b231c098318130c604c0c602600c0131178006d2b0d62ee1ec09831822700d600604c001a2b06b3260d6018f0260c604c31927813031801604c016003604c0c600c381306b02606b02602c0980b2a648ea586b8bf0f6010f86371618e29c00c0006c0b3003600606c1ac085c00301641e001b001a430d640e2cc3182cc018b33360d666c1ac01167) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := rdLv WT 10 48 0x770900300801575877090030080157193c1dc7f008320040071e8030083200400375c770900300832004a471dc03008010015a0cdc77090030080136d8770900200400568c871dc2400c020c80136dc7756c7c0080100193c1e87c008010018770907c00801000dd71dc241f00200400371c770907c008010015a74f0770907c00800461c77090035640200187740c020040056187755d030080100187755c0340c020040071dc03559030080061dcfe00d0300801001c773f8033cc320040071dc2400c020015561dc2400cf3000dd61dc0340c0200400101c770907c008010015471dc2454c03008011e5c7709153008011e5877091530080144d87723153008010018770915200c020047971dc2400c020055161dc7f0c8010000a61dc7f09002000be0e1c771fc24008002243871dc2400c02000d90e1c771fc24008000e126709003008003c08d0e1c2400c020008d0e12671dc2400c02000384a9c2400c021e4383a98241e803008790e187709003008790e12871dc240dc03008790e1c2400c02000790e0ea70907a00c02000790e1c770911b00c021e43871dc8c008000e0a66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 184 282 0 0xd84300033971de64c11c83a5ce39ccd8030a664e3fc4cd87b33608654d1ee0cc39b1ae66c3d99b004c5186b0468ef14604c1ac8df4dd813415a1acdd8a302682b4560d600c0098330132660264cc00260330264cc04c00306604c059930000300004c1980075c02734c35809a331af0038a70270ac01b002692c01307b02607b2375c634e04c1ac0981ac099f3) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := rdLv WT 10 48 0x7709003558020047d71dc2400d56008bb61e87c008010017061dc241f0020040037dc770916f00c020047971dcfe00c0241001001c772c8020c8010018774587c00801001877090032c1680040071dc2400cb0008015b9c771fc242c0020040071dc2400c025b401001c77090032c1660040071dc2400cb0008015b1c773f8030096b0040074e02400cb000801001c77090032c0020056a71dc032c03200400591c773f8032c0320040071dc241f0b00040061dc241f0b000801001c77090035a4b0001877090032c1600040071dc2400c025a0012e5c77090030080159d8771fc24008012e58770900300966004b974e02400c02004b961dc2400c020056561dc0300832004b9591c773f80300832004b971dc241f002004b961dc2400c0258c012e5c773f803008012e4ff71dc242e802004b961dc2400c02004b9589c770900300961004b971dc241f002004002e5c770900300960004b971e80300801000dd0cdc77090de00801000dd70900300801290ea60907a00c02004a461dc2400c02004a40cdc7709003008012900771dc2400c02290f261dc2400c0257c01291c770915e00c02004a47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 188 289 0 0x730134961accd83580018000986b48f9009dc0986b019804c05818c04c1980980302602c118358130c604c3181300664c0581301604c058a302600cc98a30d601326f1461de04c319378130066ac0188b00166ac1186b00c64ce08618cd580311600b35600b35628cd580b0066ac5186b0c64be6ac0188b0162570d610c0d80311602c018d580311664e45c419bb02721e0ac03666c21806e45ccd82199b9070f666c10d2e600c2981b08600307b2e699b00614c01973) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := rdLv WT 10 48 0x77090030080127587723003008005d9877230035d402001877090035d4025d18771fc020c801000be71dc020c8010009361dc7f008320040024dc771fc020c8010010d71dc7f0083200400225c771fc32004005cd8771e8030c8e00018771fc8c0080100187a00c020c8011e582400c020047d3a987700c020047d0cd8773f803008011f58770904300c020047d71dc03008010007d0cdc773f803008010007d71e803008320047d61dc24008011f4c861dc76230020040061dcbd008320040061dc7a008010017261dc761e8020040061e87c008010008d61dc241f0020047962dc7a1f0020040061dc76008320040061e87c008010009261dc241f0020047d61dc8c1f0020040062fc7a1f0020040061dc2400c021e51861dc7f008320011861dc2400c021f51861dc8c00c020011861dc7a1f00200118645c770907c00800461c770907c008bb46187709003008bb4617171dc241f002004bb61dc2400d560087961dc7f558020c80061dc2400d560087d61dc8c00d560080061dc7a1f1560080061dc7c55890008006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 498 292 0 0x4c0d800c02600c0d8130360260000602601b02601b000687e08c1b3c0986b019813129b639cb6bf1c7002608c04c11804c24dc3580408c004c0c98230130460013046001324bd118105c54e000982ac12604c43620c4360026493a2303078130e60026049808c00982302608c009879e00602600c004c11809823026008c004c1180982302608c01cf8a1c0131bb92f176040e3c4fe002608c04c518098a3009a5301ff8130d600cc02e78130d6009835c9383302013092c2db8b1c09a4b0013066001306b013066013000300981981306b0139a604c06b06602643601303d8098000180098330260d601306b0668ac1ad2186b0afc5986301980306690c35857e2cc18c1980985302600c0134d30d604c0d602606601321b0e604d25801300604c00c19809803580130660260d6013) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := rdLv WT 10 48 0x1dc2463403008011e5c7709003008011e58c71dcfe00c0200479401c770918b00c0200479709003008011e5283a9c2462803008011e4ea71dcf500c020047961dd8900c020047961dc2462003008011e5c770904300c021e58771dc2461803008011e5c2400c0200479614ea70900300983004793a9c7709003008011e58471dc2400c0260c01401c770918200c020047976042400c0200479609003008011e4ca61dc7f090026000061dc2400c026007961dc7f090025fc0061dc2400c025fc7961dc7f0900200513609003008012748d61dc7623002004002f9c771d88c008010017e71dc7623002004005f5c7723003008010017d71dc8c2f4020040061dc8c00c02004cc61dc8c00c021c40061dc8c00c021c00061dc8c5f0020040061dc8c00d7b0040061dc8c00c020057a61dc8c5e4020040061dc8c00c02004005e1c771d802004002c58771d802004002cd8771d80300801000b371dc8c5dc020040062dc761e8020040061dc03008011e53961dc8c00c020047961dc2400c01274ca60900300801274ca62300300801000ca62dc2400c020049d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 277 295 0 0x1315602601b0860060ab0260cc04c06c0009823013046013000c013046013036000982301304600980321b001821803046efe04c02302608c026000c02639b800c02600300985300308b00260cc09811800601300060460018098001c67b9781187f813066046026011803be04c1980261ac198804c023004c19813011804c11802608c04c118130460001306ff000c21801321b00060131bdc93f0060402601bbc00c09803026) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := rdLv WT 10 34 0x1dc7f009a00040061dc7f09002000b561dc7f090b40080061dc7f0919f00801001c771fc240099e0018771fc24008e00018771fc24008016758771fc245ec020040071dc7f09002004bc61e803008011e433609003008011e59c63f87a00c020047961e803008011e4d864dc2400c020047961dc2400c0266c7961dc2400c026687961dc2400c0200599609003008011e59861dc2400c021c47961dc2400c021c07960907a0a403008011e5d9709003008011e58770919600c020047971dc2400d950047961dc2400d940047961dc2400c020059361dc2400c0200592609003008011e59161dc2400c0200479641c773f824008011e40570904300c02004793a9c241e84300c020047971dc2463c03008011e5c7700c02004790cd8e7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 297) (nx := stop_x_5) (rdH 225 8 9 213 297 0 0x4c1981f70260c60260c672c4980263de12608c1ac0986300982302608c04c1189370131cb04601304604c023002608c04c118098118930460d604c318230d6018cbdc10c013049804c06c055893026093092c4189324b00262230000004c05300262ac04c10c004c0030130a600315604d25bcb809801809806c3d801813006c21806c25800d809883013) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11 ++ stop_d_6_12 ++ stop_d_6_13 ++ stop_d_6_14 ++ stop_d_6_15 ++ stop_d_6_16)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12) stop_l_6_13) stop_l_6_14) stop_l_6_15) stop_l_6_16)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 802 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 10 48 0x2400c0200487064ea70907a00c0200487065c2400c02004870648d72dc2400c0200487065c77090030080121c190d207709003008320048706607709003008870643871dc2400c02004e5065c7709003008016ac1971dc2400c02004af0651182dc7709003008012bc1981dc2400c022bc190e1c7709003008013901971dc2400c02004e3065c7709003008012a41971dc2400c0200412064ea81dc2400c02048190e1c7709003008013ac1971dc2400c0200531065c7709003008016a81971dc2400c02005a9065c7709003008123c81971dc2400c020048a049c770900300801001a871dc2400da700801001c7709003009a60003871dc246940300801001c770900300801001a473a07709003008320040083a07709003008000e1ce81dc2400c02004af73a0770900300801049c7700c020c9a30040071dc2400c0268c000e1c770907a00c1f008010020770900300801001a271dc2400da100801001c770900307da1008010020770900307c020048771dc2400c1f008012bdc770900307c020048a71dc2400c1f00801049c771fc24008010000671dc2400c0200479019c77090030080144c0671dc8c00c0200400019cb70907a00c020040001a0770907c00801000067
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1285 0 0 0x13e22c8588b01b042c10d18c0031d60458436d66ac421b6b3560b700303d9ab0002180fc19810c00c12e10c018043000c0d90067e6000c9ec2180401aecc000610b043800c458000606c019ab0030432168431165ed3561ec4586b043435a1ed08c00306b1661ec0180d803006c9587b00188b07b10b07b1661ec48586b3560218b30d60060466ac06e06600610c059a7b0862cc00c1ac10c958030b300d8059806c359930863ac9930d63ac21821c08c0186b3261ec3582cc0d603381938460164ac358c98358758358b306b08702c7587b3b606b0b308600c04301784b010c0186b35610d0d66ac21835810c59843006008602703300608c9584300682c7586b0b30d62cc35a10c2cc2186b0060864ac018b30e9817c00c00f8b33a602cc07701b08600c1ec1ac00c0d8000c9580309ec003421800610c0186b001806c000181660061ac2cc21803043003612c2180d92b086000c0860030cd8000c3599b0b3043006059843006010c00c2cc19810c95808600c21800181b000192b00030360001804300602c0184300610c0180b0032560064f6000c0981ac04c198013003016056004c0182980580180130063ac204c00c09803009800003004c02c0180b063000000060004604c9581301694c08c001304604c08c02608c0980301600c098006c00c21801b01300b00602c0ac0001859800d1581308600604c118a332600c4586b00610c06c058018130c600602c000325600601b00ce0000180118430460993043008c01908603600801803600c218006004c00cc9800194b026003326006013000c001300602c18c000000194b41181304604c0182300604cc98b300604cc980fc01809c21813000664c00c0098030160560006256001801332600980192b01604c94c158002602ca5804c018098b302600c098530099930261ac0180b00604c00ca5a19300604c018c986b006017036c23006c0066ac000369ec06c00d01390b03642c01b12384664c08c032708c32708c326a00690c3ac02e8b310316640cc9803600c058030d600c3180301666c0032560062cc001a7b006c8000606c0001a7b006c018b34f6000726c35818d04303182b0260460c604610c0981180984340982b02181b086000601b0130ab00624c01b0b0000329600c000d84300d809811813046146003608606c2cc2180d8358000601b01302300608c28c000180b02608e4d86b0b303182b02614603580630059863) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 10 48 0x1b51dc2400c020003876d4770900307002001db509003008010487371dc2400c02005aa1cdc7709003008016a47371dc246dc020040061dc2400c02000f23a9c770907a00c02000f271dc2400c02000f2235cb71dc2400c02000f271dc2400c02048f21cdc7709003008003acf276d47709003008003c9db61dc2400c02000123ca077090030088a048f271dc2400c02040003a9c770907a00c020400071dc2400c0204000235cb71dc2400c020400071dc2400c02040121cdc770900300810000eb76d4770900300810001c7709003008013ac0471dc2400c02004123d9c7709003008013c01971dc2400c02004006d1c771fc24008010001971ddb30900300801001c2400c02004000648d3aa07709003008ef0040006607709003008011e41971dc2400c02004006c9c77091b100c0200400066077090030080144c1971dc2400c02004003b5c7723003008010001971dc2423003008010001982dc241e803008010001981dc2400c02005b0065c7709003009af0040071dc2400c0200400065ae81dc2400dad00801001c7709003008016b01971dc7a00c020c8010001981dc241f00200400065c77090033b8020040071dc2400c02000190e0ea81dc241e80300800064388
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1440 27 0 0x4c00c0580000001800130030260000600098000c013000c0001300604c018130060268e600980300009800633609602610d80987300004c00860263360269cc10c01300003c60560261460358063016604c10c1581303305604c02b02610c1581305610c1584302602c00d813001b004c05831801308600600d80009a2b0264ac0980b4098630009803008600c01ac0260d601300001804c02c0180b063013f0030b3000188ac100260060026000000300981b000130060098006c09827e00c036004c018004c02c0180b06302000003000130030160000180006c00c0980302600622c0d8006010c0180b00610c0184300602c00184f6006004c11604c22c00994b3e301300308b00302610c00c0004cc981329604ca5a04de580013064c01804c04300600980006002600c3c60024e00616600c01332608013003001300000300990d801a7b0000981b02600604c00c21801812704301300180260003002600c3c600400300009801813000000180009800316604c00062cc00c000098000d39810c0e71160861ac218b308600c0cc03602603606600c42c198000c1ac018eb03600604c00c0580302600c158030160000181ee41be72c06b84336b0861ac21b6b08618c08604c08c24c08c2181302301308604f0260ac08600c0d8018eb001180180b000003011800325600604600611711604c21833c01843001843006421801821803086000303600c0980308600c0980308600c2180003256000c08600610c00181b00604c0180b00604c0182b00602c0000c2cc00308600c118030260b31160861ac218b308600c10c0181301b01302302608c28c1181301b08b08606c01859810c01822c08f000181b00604c0180b00604c0182b00602c059800061661401806388b0060d6000303600c0980304600c098030a600c118000652d05f83580308600c1180302600c1180319308608704604c4584300304300610c00180d8001885801801300b00602c0ac00000304300610c00c03600c0980301600c0980305600c0580598001b00610c0032560001821803086000c06c01809800192b10060ef02dcc981300337682cc15e0d641616618c0ac318130a301322b02678c0acf182cc0981583180303600c0980301600c0980305600c059930060166000332600305383580064ac000c13e06c098334018530030264ad0f60d664c098030a600c09833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 10 48 0x2400c020040070cea71dc2400c020003870dc770900307002001c371dc2400dc200801001c7709003708020040001207709003008011e40471dc7a00cf400801001c7700cf4008011980071dc2400c0200038705c770900307002001c171dc2400dc0008010000481dc2400c020048a011c770900300801001bf71dc7f0900200400049c7709003008010492671ddbe0900300801001c7723003008010001271dc2400c02004b9049c770900300801001bd71dc2400cf300400049c7709003008010495471dc2400c026f001001c770900300801049bb722c7709003008000483881dc2400c02228120e1cb71dc2400c1c0001270900300801048ea1cdc241e8030080104873709003008010488d1cdcb709003008010487370900300801048a71cdc2400c020050b0487371dc2400c02048381cdc7709003070020487371dc2400dba004121cdc770900341c020041271dc2400d07004121cdc7709003008011e47370900300801000eb3a9c7709003008003ac3871dc2400c1c008003adc770900300801001b971dc2400c020047960900300801048eb1cdc7709003008011e41271dc2400c020051361dc246e00300801001db50907a00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1558 42 0 0x980580361672160013000c02601600c0583180af800300980018013003001300652c96c0055c0180262ac013003016056001300602600c29804c03300600980301300602c06c21801802600301300316606c0180985580312600c59800018b30018204ecd802600c42c04c28c00981ac01804c066002600c02600d66c00ca581300001801300602c18c0190300000c0098003002600ca592d8000600980301300b0018026000601b0061ac02c0180b063000316600062cc00601300018002600c098030160000300261870430026086dac02612604600130a786302609b9cb021809a4b00000260060cc14c098034e600c1980013003016000000c026063c00c2fe04c01804c0006000980302600c098147012f000181b0001808600c0580308600c218030160064ac00c9ec001885800c09800c0d8000606c0181300602c018130060ac0180b00030b30006166003002ee04c000180260064ac0018004c00600980003256006000980302600c0026000c5980006001300180260000c9580181b00302600c0980188981b000303600c3d80301600c358030c600c058027b003040098000030b78130000c2cc01300180004d18c0060260060006c0b381300d804d2588136d60260030001300860130863360269cc10c000980321b000c85803000d8804c005bc00df98001300604c01813001839800604c01a0d8000c001b0018b301b0098033631001804c000c006c0980300981b0001300313d813000d813057c01806c026001b10026036001384606c026000d813055c0181b00980360004c006c000980030013216000606c10c0d800301b021806c2580980181b043000d813003002600604c0d84b02612c0d84b0006c01801301dc85804c1161672160013086000980300098058030160c600af800000c02600060013003013000600130061e300062cc00ab8006004c55804c1980261ac19802600602c0ac00980305303300302644e60260360261560004c0181300604c03602600c298030a600c298900181b00604c0184300604c0184300610c00030002600c86c0060010c0098000c001300604c01813027e024e000c0004604c0b3001303604c0d81300d80981181304606c4581b02cc0d80980d80981181304614608c0980d81303611606c0008c0992b02602d298118002604601304604c00608c018130008c000982301304604c11813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 10 48 0x7709003008013c00471dc2400c020040072dc771fc24008010000471dc2400c0200400729c7709003008ef0040001207723003008010000471dc2423003008010000482dc241e803008010000481dc2445803008010000481dc2400c02004b9011c770900300801001c971dc2400c02004007200481dc2400cf300400011c770900300801001c771dc241e803008000e00481dc2400c28008000e00481dc2400c0222838011c77090030a002004000120770907a00c1c008000120b71dc2400c1c0000471dc2400c1c00034011c2400c0200487010ea70907a00c0200487011c2400c02004872340472dc2400c0200487011c2400c0200487010a77090030080142c87011c7709003008870e00471dc2400c1c00887011c7709003008013940471dc2400c02004af010a781dc2400c022bc38011c7709003008012bc3801207709003070022bc0471dc2400c02004e4011c77090030080138c0471dc2400c0200400719c241e80300801000f671dc2400c02000383d9c770900307002000f671dc2400c02004af3d9c773d40300801001877090f500c020040071dcf500c0200400011c77090f500c020040001207709003008016c00471dc247140300801001dc41dc2400c02004af7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1327 51 0 0x36004c19803604c00d8098b306606c00c04c03602601600c0581580003b36885c3fe0861df0266d610c02605602604612604610c32e04c2192982308604c0ac318e5843013003004c00d8032160008c00060026156503ee001875c09803013003003602604600c11851800033c687bc004c08c04c08c018eb0f380982301304604c119e3401301604c02c006009801801b0061ac02c0180b0630000316600c006c01843003602601600c058158000301300b0036001873c09803013001802600c59800018026006c8130061d602c00c05815800033c680db809a2b02600c598033c6809a83026016004c000600d8030d601600c0583180018b300031660033c680350601300b00678d0f38bb16600c06bc04cc98130062cc09036bd3000001871c098030130031660018b30260060260000c013006c59801a2b000600d80316604c018c98018b30062cc0000c598018026006c013463001809806c04cdac409b6b013001804c000430331ab000098033f3000c16604c00062cc0980031009800e380180098000062cc09800c85800310b02600d06c0062160061660060130066c62003000980006004c0d800260000360262cc09806c026001b10026036004c0d804c0006c04c5981303600002606635616602c098eb0862cc09a2b0004c9ec804c05816604c0582ccc98b34f604c7599316602c218b30268ac27b004cf0d3d804c4f60004c2ccc982cc04c1660131d60013008604c218ed8098b304336b000098010c0cc6ac04c598218006c002602c0ac001b03300302600461761b70d780098230eb008c258231930130368026001b0061a702600c8ac0580180b063000c006d00018b3003004c00d8030cf8130061930032964b60000c0230004c008c098231930261d604c000230002600c0980302601b01302300608c018531200303600c0980304600c0980308600c1180006000008c0004c08c04c08c02600c1180302600c11803026006009801801b01302300608c28c0006001302301300602c00001300018b30030000460002604601304604c0182300604c008c01308608c04c1180013) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 10 48 0x22c7709003008002bc3881dc2400c022bc8a0e1c7709003008001243871dc2400c023dc000e1c7709003008012bc8a71dc2400c0200400125c7709003008012bdd371dc2400c0200400749c2400c02004af2347372dc2400c02004af1cdc2400c02004af29c737090030080142caf1cdc7709003008af0e07371dc2400c02004af0e07381dc2400c1c008af1cdc7742403008012bc7371dc2400d07008012bdc770900341c02004af1ce0770900300801744af1ce07709003008003903871dc2400c1c00800391c77090033f40200400709003008010008d741c7709003008000e1d071dc2400c1c00800741c77090033f0020040071dc2400c020040073ddce1dc2400c02000387738770900307002001cb70900300801000e371dc2400c02000e30e1c770900307002000e371dc243ec020040061dc2400cfa00801001c77090fb00801000af71dc2400c02004002a4a781dc2400c002a43861dc2400c01000a90e1c7709003008012a473709003008013b00067342400c020040061dc2400cf90003861dc2400cf9008000e1c77090033e4010003871dc2400c1c3e402001c77090033e4011c80071dc246dc02004002bdc7709003008002bdcc7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1681 73 0 0x5ce2cc3d80d81314781b4230f60361ac00c0583180b1438b30d612780306b173a00c02c0199384600b2561ac0186b4f6030f06b0062cc35a2d8000980192b01604c86302602c5980993d804c05809803590302603604c018058130160c602c598130d600ca58030d604c5de037e40c0162cc358030d60263ec35809a40c0d68461ad3d808600602c18c0589dc5984300304300610c9ec2984300604600c02c018c982183308600b1d60432000984306600980192b01604c94c15802629602616600c0982981300b0134560002600c02600c02c018098430660162cc09803001300301605602c59800530059f9800264d60261cc04c3ac00431002301304600013000230e69ec13787300468130230eb008c64c0118eb023363004c9ac04c118026010c64c043013108c004ce0098730264f604d0b302601750c02645604ea1a8730269ec4be08c04c758c980b046809878604f6009a7b002627b026059804e718c9804c64c09ce300230260460004c02301304612c0133f300133f304604c64c01300349600260463ac04c1182581181332602c02640c0990300098058030160c602600622b026006013007b004c7d86060261ec04c7d8099db1f6001300652c96c09b030030262cc0b3c02632604c00c00130eb004c00c098030098020003000130430003600980b0630162cc04c2c70061230003600981b002652c96c06c00c04c00c44c000980302600c004c020000c013000c004c02c0180b02b0000616600c00026036004c0180b00604c0d8130006c000980d8130006c004c0d81300606c018130360133730009810e42c001304604d0ac0004c9580b02615f86302602c598153804e15809803580337b0a8c04c0d60131ab001314b02615ba5b013546006004d51802609305602624c158001312605604c0f6035806302686350260860ac0981982b0260158130860ac0982b0860ac218002600c0980300260200006056001305602610c19800989302b004c06b03306b13787b03600c4580b459813006801303c6115813099c0000000166026406b0261e30d681661ac878c0986b5d60358130f186b12f8b306b005986b0a604ca585302cc01342186b05986b01321b0263ac12404d39801300598131d60263a6204c258001e30130ab0261e30f602cc013024c01301ec09800003f85984b0864e616610c09810b0008c000981b02606c09806c04c08c0982303622c0d816606c04c06c04c08c098230a304604c06c0981b08b036004c06c098000000206001806c06b0063eb0069ec0840c00c001300604c018001300604c01813000030000d8098030a600c298030a600194b000181300652c00000c001300604c01813001804c8180000604c00640c00302b000982b0130860cc004cf18158026035819809a2b01300601600c004c00c0583180b16602600c81804c05804c03581b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 10 48 0x2400c020c8010008729e0244580300801000877090032c0020040021dc2400c020040021dc87090033cc020040021dc77090030080121dbb7090030080021c383a9c241e8030080021c387090030080021c8d0e1cb7090030080021c3871dc2400c0221c8a0e1c7709003008004403871dc2400c02408000e1c2400c020040021c383aa077090030080121c8a70900307002000873a9c241e80307002000877090030700200087235cb709003070020008771dc2400c1c000870d1c7709003070320008771dc2400c020048774dc2400c02004003948d71dc2400c02000e50e1c770900307002000e571dc2400dd900801001c241e803760020040071dc2400d0100801001c7709003760020003871dc2400c1c76002001c7709003008870e07371dc2400c1c008871cdc770900341c020048771dc2400c02004af1e5c7709003008010010071dc2400c02600002bdc77090030080144caf71dc2400c020040075dc772300300801000af71dc2400c02004002cdc7709003008002bd7671dc2400c02004af759c770900300801001d571dc2400cb000801000af81dc2400c02004b92bdc770900300801000ff71dc2400c02004af551c770900300801001d47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1621 100 0 0x13b5418034f680302639f0068330034cb10260ac04c001804c00c04cd5833004c64c11804c158a000664600062cc001821600c06c018013022c1981300302b00030402600c04c00199180073c000c004c01804ceac0060004c01802600c04c2184b00621604c01809805806c0996d8ddc918132460268a6001809803009a1588138560013006002600c058b3004e1581ec01809807b001300180980344300180598130000c201300018009800c098000687b423000c3580586b0160c602c5980187b00603600c00d92b0f600c3d801a7b01b783d8031661ec04d12c000130160c6004c0d81300602607b09183d923000606c5983d81300b02602c18c05813003026001b1661ec0187b02600c098032261ec04d24607b5b609f24632636706604c85800684342300303da7b0030d601610c0583180b16600610c0184327b0a610c00c06c0180d82184b08601b2160430b6c04d6d81301b004c00d804cf8d6d813000c0133cb1026f2c0a8c1a780980187b004c018d5800262cc04c64c04d51813000c026000c0130060130018098033db000601660804c000600980071c00c004c00316602600c0268f605a6013006036002678c96c09ad300302606c009ad300809874605060026a0c0261666ac598002678c96c09a8319302602cc0267260030002600c01300602610c258098b302600c04c21809812e42c01308600026091800130160c602600624600602600d60130b6c04c0d604c22604cd59130004ca592d8135b60060260062260060004c0181300601300001804ceec04c75800098c9809810c1004c00c9580b0264a60ac001300602600c29804c00608c0180004c01813006009801813000000c04c000c001300604c0181300180130000600981b00130001b01316604c036013000d802606c009800360262cc0981b00981b009801885804c0036002642c0d804c8580099f9800983f3002600c14c02600c02c018098c9810c758130062000984306600980180b02b002600c14c0cc04d15802600c02c01809835802600602c18c04c00c06b00b013456001300b086026326002608c28c00981b08b02608c05859843009a2b000130860cc004c0581580130060a600c11840982b05fe04c1980130060261ac198026003166013046146004c01829803046200980180984306600980192b01604c94c15800980305300608c04d1580980300b006002600602c18c00980b009806b01345600004c02c218098c98130162cc10c0004c05815800360660261ac5ee10c3ac00c09a0d86b4f604600c02c10c8584306602180180b06301629f00301ac01600c75810c8002610c1980260064ac05813253056002600c14c0166c6000980300980300b00602610c198030eb02600c004c00c0581580130060a600b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 10 48 0x77090030088a0e07371dc2400c02000382a9c7709003008002103870907a00c02004000e07381dc2400c28008010007381dc2400c020048a1cdc7709003008010008470900307002000ea1cdc241e803070020007371dc241e8030700200073809003070020008d1cdcb709003070020007371dc2400c1c000341cdc7709003070320007370907a00c02004720007380900300801001e21cdc770900300801001e11ce07709003008017800070910900c0200400235cb70910900c020040071dd0900c020c801001c7777c2400c020040071dc2442403008000e1c770910900c1c0080071dd0900c020c8010007381dc2442403008000e07381dc2442403070020007381dc2400c02001de1cdc2400d0700801000ea70907a00d0700801001c770900300801001dd71dc2400d0700801001dc81dc2400c0242001001c770900341c02420010020770900341c020003871dc2400c1c41c02001c770900341c020047971dc2400c02420010007380900376c020040021dc7f090020040021d9da090030080100087709003008ef0040021dc8c00c020040021d82423003008010008771e803008320040021dc770907c008010008771dc2400c0200087461c77090030080121d057
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1588 120 0 0xdb08c0d801813003009800d8b30360061ac02c0d80b06300361ec098958030125c01b61d81b0060918b9c001b00302601604c0583180b02600604c3d8036c4b003712c5be03604c5980d800c098058130160c602c0980180981b0b3006006c01a2580db12c00da006a8c198230060860cc64c1184b06610c08c5181b50601301604c02c06c10c003604c00c01302180186b00b03602c18c00364f606c08604c4ac01806c12c001b56603604b16b80d84b03604c5980d800c098058130160560006c5980d81303616600c006c0ec06c04c06c04d5181b3e30036006036326006c09806c5980360af2c0a8c1d8bb22b83b176006a8dc5804c00c0995180981f63261af20b80981b786913c0131f6000c2cc00602608033db0006166006026000c036200d7a6000062cc001804c00c0b782cc06c01804c00c5980d80300981dc7b000d81300300980d8018b3003600604c64c099e325b003604c01b0076cca0ec3a302830b30360b3506059804ca0c0b321b813217864e718133c64b678c283059804d06608dc582309603600981982b036000600980180980181981300b01b096003600c04c02c0980b02b0006c018002600c0d8099fd8009810c000980046000982302608c0264a60002600c42c026451804c01821b8130d6033002600c0580190b0098018009800018001342b02602c318001385604c01c2b00600d602606b0004cf2c0994b4b604d51813006a8c018a8c100130d604d51813006a8c018130660a321781345601b0070ac02606c0980b03600d51a01303604cc981b04b03600604c00c026000d80181300b02602c0d84b01604c00c04c01b0058a3000d809816703642c06c0990b096001b3fb04b01604b0230bb0233fb02332612c83e41700264e612c2181308604c218001300602c0ac00069cc009600c2ac2581b01300610013003016056004c01802600c2980cc0181309600602c026406c0181300602c0181300618c0180b03600c59803166003004c02be0006004001b00604c0199300604c01a5b00652c00d8018598003004c00ab800181b09603600c0980315600c099f980312606c01bf300006009800183308606c04c12c0980b09600980301300000c02600604c498158498158134ab079e04c4981587b0261560263870f635f4098003be006b9b582b08624c0ac001301ec09b6b4e610c01885804c01801300000604c00c04c55800605600300980301300cf0660260cc04d976a004c01813006026401cbb20dfc3570032000eb8018e0000010b00325d840982b0009a5d801804c0cc01802600c09817e0cc004c118409cab00980188580983c7956013006069e04d45801300b706600098c9833080981583bf002600af166002678c0ac0098631bb02628c098a26004c018002602c18c00981b02600c013007b00987360edc000130660261160262cc09833) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 10 48 0x1dc7f0900200472001c777a82400c020040071dc2400c02004720012681dc2400c027a401001c7709003008011c87971dc8c00c0200472001c770900300801001e871dc2400c02001e760900300801001e23a9c770900307002001e271dc2400c02005e6001c770900300801001e571dc247900300801001de30907a00c0200400778c770900307002001c770900300801001d33aa02400ddb008010007371fc24008010007361fc241e802004001cddda09003008010007371dc7f09002004001cdc2400c023bc0100073709003008ef0040023473809003008011e48d1cdc7709003008ef004001ce08c00c02004001cd82423003008010007371dc2400c02001761cdc2400c020040047c7371dc2400c02005ac1cdc7a00c020c8010007371dc7a00c020c8010007380900300801000921cdc770907c008010007371dc2400c02001181cdc77090030090c00400709003008320040029c7380911600c02004001cdc2400cb00080100073709003008320050b0007380900300801001c81cdc2400cf30080100073709003008000e0ea1cdc241e803008000e07371dc241e803008000e07380900300800234381cdcb709003008000e07371dc2400c28008000e0738
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1518 150 0 0x98630098318118004e85863111c04c2182b026000230004c08c02608c0980304600c10c11b8b00608c1980009805803016056000001804c00300098030a600c2980af80030098006001300608c0185308000c026000c000980302600c0580000c004c06c0988ac000980302600c0980303600c099158030260f1800603600c098030a600c098030a600c298166000602602c006c00980184300260036009806c002606c0981b0260006c00c0002602c0ac001b006600c06c218036009800d80301300b02602c0ac001b0060260004604c9581301694c08c001304604c08c02608c0980304600c09800460004c1180300982302608c0004c06c098000d8002606c0980303600c0981b01303604c2180308600603305600c0cc000c04c59801801b0060260811ab4604654f066811a0cc08c19a4f7247921d223b6b082b0b466d60ac2182b0c384305610c158430008c2582309608c2582309608c9cc218008c0cc08c0cc08c1993bc8fe0460130560469cc0cc04c01184b04612c04c01885808c0060230000c026006c00c002304302308608ca8e10c08c21939c8ee04c158234e60860460098002301304612c0984b04612c11809ae1800605604df23780180262cc09801813012c01315fc19804c00c04c4019f980062cc00c04c059808606c02609604c0584b1204600c1180306600c518030460cc08c0182300622c26b88ce00608002fe0000008580204600c118030660060cc08c0064cf22f90b017f819813003009801180981b04303600604c00c026000d80181300b02602c0d84b01604c00c04c01b00060260060cc00c82b00030b30018036086001b026006004c00c09801b02600d3980303620ced180302300310b0198a7e28c198118018457176a2c0cc004c3ac2ec0cc64c04d051913c04c75ae185980260cc01815800c10c2cc10c004c0cc45183302b16614650f0b30260560130a301302b21f81314622b00a30598130c637618c04cb7606c00c09801804c0006c00c098058130160c602c09801809803600c0cd40981b00604c0180581301605602c02cc298258030002600d3984b08608c51a8300622c1cc19945c01a0cc040460cc00c1a1aa3009801804c08c64c04c0cc15801a28c000cd0c0018bdc598018003600c0d94354180311627f803116026343116009801815800181160260960068330060ac40019a18006026005dc00c03600c013001b85606d14c03600600d805806c09806c0180b16600d82c2b0bb003009801804c98f6ec00ca8c95ee2c1030db907c04c94e49f03708d004c8180988034430018598000602600300d8200d8660006013000185980d80301300d800c281b846809a8302602c0980581b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 10 48 0x771e803070320040071dc2400c1c0c8010009282fc7709003070320040081dc241f01c0c801001c7709003070320011871dc7a00c1c008320040081dc2400c020c8010008e81dc03240020c801001c77090020c8010002d71dc2400c1c0c8010008d82dc7709003070320040081dc0307032004000d1c7709003070020040024a0770907c070020040071dc241e80307002000a781dc2400c1c0003429dc770900307032000a771dc2400c1c00832000a781dc244580307002001c7709003070b00080071dc2400c1c008b961dc2400c1c42c000d1c77090030703242c0071dc2400c1c00800721c7709003070f30080071dc03070321980061dc03070020c866001c7709003070000e0ea71dc241e803070000e1c7709003070280018770907a00c1c008000e207709003008000e08e71dc2400d29008000e1c7700c90008000e187709003240020003871dc24008000e02d61dc2400c1c0008d0e1c7709003070000e11172dc7709003070000e1c7709003071240003871dc2400c1c000340e1c7709003070320003871dc2400c1c2e002001c8b1dc2400c1c0080071dc2400c1c0a002001c77090030700222987709003008017ac0071dc2400c0200472000f08
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 2011 184 0 0x32610d734c64d046064c01acc986b32604c1ac64c01ad8d8131930d664c3581301ac0994586b3260ec1ac559f7c0987b3260d632604d16664c1ac1186b0261acc981301b4560d645606ecf1a0d63c61acdd86b0261acdd80d8e0d61e30d604c3eb86b0c6005986b3260d645603261ec06c3580192b0161ac8630d60160b30061ac09900d6c6c098030f186b02606b45986b059835a3268133d39f33cf9e3c00cecf42c64c0180986b02678702314664c0d88b0268ac35813016777013419804cc98002652c1d7cf58004c01802664c098c6c0980329604c2980cc018133268031931dfc06cf18018c98018f1864c29b333c61930a60e300678c094cf182b29678ca58f19934559d5c00606b1930268b33261ad0260462cc0986b32604c00306b0061ac03600c298030a600c02600c29800603600645600c06b0006c6c00d0ab0268930f680180b32600c14c8034568130a302645611bb3c694c159bb078d1661ac78c598318e8e6ec0988ac0983c60cae2cc318001664ad0d632671754600061ac01b01ac019e325b06ff0032d3000199306b03260358059419931cbc1ac64c1ac099e325b0d604c06b0266f75061ac1660d600c95a02c09a2b0261ace4e02600d1bbc598001332604ca58132968134b604c01931001300b54604c01aa300604c001b00604c0199300604c01a5b00652c0362803256000066ac501b2568d592b00013d92b006d0066aca40184ac01822600cd59200c95800006004c019e325b0000c04c00c0013032600980b0009b1b02600cf192d813326004c28316604c022c04c02c4580130032964b6116006004d6d8018098003004c01993081300302600c0980300264ac0000602603604c0064c0139a627ac09993a16326031b032618d8030050600c99800607600c098001802600c0980302600c026cec01802600664c018c6c000652c09800303602c06c02db01b026006c0583581b0160c60360065b600600d80580d80580d664c3192b0d602d0d618c0580c98030a8c3d80354600c1adc00d600c0981ac1051b0000064c0580262569b6201600014183b0160c981300b0264ad19345604c803026687a161eccbe64c3580316600c358c8e04cc9813200cc3ea8c0d803048c001b00302601604c05831806c4ac01892303616600c06c04c2cc06c01800980b02606c001325600d81300606c01813006c04c018b3000d81301b002652c09993002600c0980302600c32602604f600ca580332600c09800601b04cc018130c986b00652c63627b0030026326004c00c0583180b00664c009802c95804c0199300604c0199300602664c06b0098031660d602606b326200d80332600cf1804f6001833319300652c66627b00329603618ca586329618c4ac0194b00618ca58018632960c652c3180d87b0360000c0d8030d601600c058318958080193d803003600c0988000ca58001b004c3038b300d80186b00b03602c18c06c8b30364f600c006cc9803016200c3581b43180180b000c95800604c0000652c000cc9e04c00c04c17fc018000360161ac0586303602c06c0181b0061ec06c04c78c006c05800360d600c0583189580003006c62701ac00cf192d82fb801969800c003260d645603261ec06c3580192b0161ac8630d60160b30061ac098c6e01ad8d8130061e30d604c0d65ef1661ac1660d601300036002606c0981b0262cc0d8130030400980d802652c02600c0d80302600664c06c0981b52d80d94b40d804c018b30001b29600101b01130098064c01300314b02652d80985980b0030102600c0a36016004ca580b0062cc04c01a8300628307604ccd8a0364ad19b25600027b256480da00c59803459803459a00c25600606c803336480325708c013d8018000980b02b0001b02600c2180304321648c2183300610c19813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 10 48 0xb71dc2400c1c0c80071dc03070320003461dc2400c1c00800249cbf1dc2400c1c0080071dc241f01c0080061dc2400c1c00800219c77090034b8020040071dc7f0901c00801001c771fc241e81c0080100207709003008010007b71dc241e803070020011e81dc2431c0300801001c7709003008012018770900300801001ed71dc032400200400449d361dc03240020040071dc0324002004007b1c7700c90488020040071dc032400200400481c7700c90008010000771dc2900c9000801001c7700c9000801000ea71dc7a00c9000801001c7709002004000b4ea71dc241e802004000b5c241e803070020040023602400c02004002348e71dc032400200400235c7709002004002342d71dc2400c1c008ef0040081dc2400c1c008011e5c7700c90008010011171dc24008010002d445c770900349c020040071dc2400c1c0080144dc7723003070020040071dc2423003070020040082dc241e803070020040082dc2400d2900801001cb71dc03240020040072dc7709002004000b5c7700c90009240040071dc2400924004000b5cb709003071240040071dc2400c020040048dc7709003070000d08f71dc0324002004000d1c7709002004000d02d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1985 255 0 0x999304101301e30261acc990268ac09a78c02616602600c249c00b301301b02603600c099078c0048f85980303600c0983c6001822b009a00c78c115800d8d8031930260030098f1a04d158134f180130f187b0b300130061e3026801813166004c8b302616600c01000980d8130001b026059804c2cc01303604c0181b00604c0d81303645610261e302622b0264dd81308ad02648b83c6811580f180cae000000b302664d3c6264c099158464c9e33263c602cc9a459a64c0180581e300b0016604c06c098326003241e301664ac0180b1202cc01b0eb01b0131d602c0d80302606c0582b03602c06c1ac001b004c018b3001b15600c0d80308604c08c24d2982339608d12672c09a5308af072cfee1acf7e0c63a79cb02672d2d90e580266bf35386302618cb1e40f05610c1584379639600f29604c08c4982301302306b08df39604c358229c1187ef1edc64c11804cd3e2a31d6008c04c75811806c05a5301192b0230260060130b30a608c01a10c1185980302325681301ac64c29aa8c0008c0992b02602d298118000982302604601304604c0182300604c0002344f842c03608c7af03628c0d8230001a3c9ec06c0008580d843036116000360013016056000d81980181314b00265f60130360004d8d80302629614c5f600604c06c02614b32603604c72c000d88b01b00606c018aec04c006c04c03601329640026c6c0181314b03620cc0993d803000999301314b140004c0181ac026c6c0980329604c29804c0330060132960004c19801332600980326980302629614c06600604ca5804c00c0013006001363600c098a585306180181301b00601332600604c6ec003296000614c000c04c006c04c03604c269804c52c0026c6c01b019801802652c0994b409cd30004c85804c28c002606b026c6c0980302614c009806600c098c98006c5b628c06c1930006cb6c00c0a303664c0d832603688f4079933d38033c600cf18c985300614c68715180354600d51812982305652c11894cc98ab026911e24cf3e1ec0c9a1fc010ee001813003680300360009800c04c0194b20098043380193d803081b000181b0068871930085f00327b000c2980305652c018ab026d8300602c00c1ac00c3581300614c481b0034e604c00d1560068131400df989303cba003602600c298030a600c29819fc000030004c0183d6001363600c098a581b108e30c0993d8030003622c0191d8c9806d9980d8a581b107e38c0d93d803014600d8098058130160ac0d80b0003602606c4581311606c4581b002cc00d81300606c0184303611600d81322b04603681301b45181b1e304600d8b3003602606c4581311606c45819bc06c16603610c0d8459406c01813006cec11801b1b02600681f1460073ec11806c1ac00d8098030a600c298030a60667000000ca5a00c1180302600c0580302681704606b02600c298098030a600c3599302604604c118134078233c78b319332f800980006026000c01300302664c04c00d8d80013000c026000180d99300664c49003600000c5180182b00614c003604c0d800026c6c0980329603600606c01813000d99303678c00db3303600ca580d80181b00678ca580d878c000362cc06c00602600c298030a600c29800d8001800d8131158130f181b0059806c0180980581301605602c000b301b42181b0b300603602c001804c01b1b02600c0583189580006031381300678c96c20065a600c0004c00cc9801804c0194b0068ac04c00c5981300311580001993000664c00d803326000034a600614c0182b296) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 10 48 0x1dc2400c1c0091362dc7700c1c008004e5c7723003070020018b71dc8c00c1c0080071dc242300307002001cb70900307002000ea72dc241e80307002001cb709003070020008e72dc2400c1c4a402001cb71dc03070020011a72dc7700c1c24002001cb71dc24070020002d72dc770900307000235c770900307002001b071dc030709000924001c770901c009240002d72dc2400c1c4900062dc770900307124001c77090030080048d87709003070020012371dc2400c1c00034239c7709003071290003471dc03070900003461dc24070000d02d61dc2400c1c000347b9c7709003070000d11f71dc2400c1c00034705c7700c1c240020003471dc2407002000340b5c7709003070002343472dc7709003070000d1c770900307002001ee71dc2400c1c0080047dc771e8030703200187709003070320008e71dc2400c1c4a432001c7700c1c240320018770901c0c8000b587709003070320009272fc770900307032001c770907c07032001877090030700021987709003070320008671dc7a00c1c00832001c7709003070020c80023a07700c1c240020c80071dc24070020c8000b5c7709003070320008d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 2422 313 0 0x980d81311581300d81311581b4099078c045600337800005981301b004c00c0980000c8ac098000192ee0098030001301b0134f9a81301b00604ca00cd9e04cc2f401a7cd82e17ce4271c0980302600c09999cb7e00646703600c6ae04c8030264019f3007dc00c31e013326004c00c02600006c17060380260000c0001322b01329604ca5a04d2d8130068ac01813200c09b09e818b8704e380130062cc04c3588be04c01a2b00604c80307bc026000d802601b02606c098b3002603604c59813044c09993000268ac04c64d159026c1fa0609bf009859865f06bc83ce04c0009b7000316603600c0098b301b100606c00003004c018013001859813000180da5b0032960000322b036001006022b03600c22b00601300302600019930367802600c0bff0260060130000c06cc9803326248002fdc0d89af0000329600696c78c100260000302cc0261006004c000c04c01809800c0004c0181300604c0003003617fe01301b009806c0981b026bcf036001300606c0181305fb806cf1801b32606cf1af1c01b00606c01878c0d9e329603678d158404c00c0988ac09800622b00681320f1a22b002efc0000016604002606c0980d8130001b4004c0d81300606c01813036002603604c45604c0000059813078c0980d81300d8131158130f181b0102cc01b02622b01b40981b278c0d878c201b0b301b016603600c04c64c09878c0d804c9580d88b303616600c06c0980181302d332606c032604cf192d81b01356981b2d3006000036002606c0981b02601b02600c0d80301301b001301b02600000c980b4c01983019300600980309a664d158064c59819300060c98001698326001806c01934e0326000cc180da5b04d31830034b600d1d9830001a2b002600185c381300678c96c0000030267c09801a2b006172e04c01cd33c600ca5b010032d300006013003456000c0130062cc098033c64b600001801300604c0181300601300316604c003004c0194b0068ac01a2b000c0260062cc098000c0036134e64c000601b00664c000063c660c00d1d80347652c018098000c20098019e325b020065a600c00260068ac001993002004c00c09800000664c0019158013000060098003097702600ca592d800000c133e013000c01300629600ca5b00400c2cc006001534c098b4f1930265326b2702658f934cf9ac3c573899f138e02734c5679f3026aafa16a7f115c89e0ec69e04c07604d34c1d9f30a2c07604cceb064c098326b0756f80dceb56394ee5062419302678c96cf18523abdc09a4141804cc9809800c985938099e325b02664c002664c00985062cc09934c0980064c204d34c0326009cd3157e7ac09aa9ca6f32663604c0a0c1d953064c007604c1000c9abfcad73c64d3993299c141803260e33c654d2d9534b60993078d45e96e699533c654c38d2d88098f1a04d158134f180130ab73c652f859802664c267c04c3c604d193009a2cc0982cc01332609c70404c078ca47326409a2b0269e3009859804c295c00b322b081303c611581326ec09845681328bc1e3408ac3c6293c0000016604c1051b000132600005062cc058b30326901619300b256cec49b602c2cc8a0c5980b3269e3132604c8ac23264f19931e301664d22cd23e64c59d1b09e3000b328130326c6c09a483c69016608133e63268134fb9f34f384df84cf802607cc0986b0097702612de7cc09d0b4a7802ec1d8134efa6dc99703652d2ce9470268ac0986b39380981b4c391663260133268ac01307ac098c6c000994b095f3d602693f32604c01800c300604c8c9a75c9af3c69a732600c1933c698f01b3c60069373260038c019e3326878d2d953122e78d2d94b3c652cf188098f1a04d158134f1802600c255cf1925e1660133e04c01878c099c9c64c0268b30260b3013) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 10 48 0x7709003071db0080071dc2400c1c008003c1c771e80307002000ea71dc7f0901c0080061dc7f0907a07002001c7709003070020007b71dc241e803070020007b81ddda0900307002001c7709003070020012671dc241e803070020012681dc241e803070020008e81dc2431c0307002001c77090c700c1c0080023a077090030700220187709003070022008e71dc2400c1c008007b5c77090034a4020008e71dc0307090008007b1c7700c1c241220080071dc03070900008f61dc03070900080023dc7700c1c24002000ea71dc7a00c1c24002001c770900307002001ec71dc2400c1c48802001c770901c008000b4ea71dc241e81c008000b5c770901c008000b5f271dc24070020002d7c5c770901c008000b52071dc24070020002d7c1c2400c1c00800234ea70907a00c1c00800235c2400c1c008002348e7090030712900800235c7700c1c008002351a71dc030709000800235c770901c008002342d71dc2400c1c008ef001c7709003070021e587709003070020007971dc2400c1c00879235c7709003070027bc8d71dc030709000800445c770901c008000b51171dc2400c1c0008d445c770900349c020018770900307127008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1998 409 0 0xc001300604c01813001800980000c2db6d391303b5b648c06c04c01b00603602664c0181329696c8994b226006b6c098018004c0003604c09a606c0269a696c0099cb02672c099d2e72c099cb6efa5b396a9a6396dff002692d81302dbe69a83c099afe859a9c48723bbcb1af8137964b68131cb026dec72d07fde5800984d30098e5b75d9a604ceaf39605b3800986b11fc099d3ef2c0981b4eb064c098df706cfb13c5af9935038d3e5460019300d94b6ef94b62973ac02600604d5468598032a30373ad004d6ae19302600dbaf34d546009770098018130000c00260000337b0a8db2ec4703b546e2c0132a300981b00602664c018132964b652d51801aa30260060136f683b009aa302600ca5ab4f32606c0999373faa30002664c0994b02652d02696c09800c982d1c004c3581354604c01aa300604ca5ab3f32606c09993723aa3356280d97b46acbd80009ecbdb61c61f8baf0366acb374ff90365ed3d9a3c0d811335649132f613d9131000b2f01b11311ab0365ec8006c9ec000d802601b000994b25b01b0030026b6c00c002601b0260362cc0006c04c03604c0360130360132964e07036001356d81327b0060260c980131930098a58a026df7326004c3585938009aa302600d5180301301b02600000c980b4c019330193006009826600e6999363632631b16980068ac01801300604c0181300602600cc6c098006009803296401a2b006026100327b006003602601b02601b00981b026134c81b0260060098a58004d6d801802652c0994b409cd302632640980c98004ca5802632600130d60269a6026a8c0980354600c0980036009806c00994b25b01b013003244c0985980300260193004c52c0994b602664c0b270130d6004d51813006a8c018131930006c64c06cb6cc581b4d30c98001b5b600606d2d8a581b32606c19301b006bbb07c58f9934fb8033c600cf18d0e54600d518035462c664db7e52d52d929696d34c06c96c06caec52c06ce5852c0d92d8c981bc160036abb0364f600c06ca581b14b25b0632fb29606c0a5825bc6652d2d9e30033c6bec00d2d80d9058b9934f783196594b3260a5a03696c52e6994b4b678c00cf1acb0034b632600d92d80066eca592b052c00d92d8c98033c6080193d800ca5801b00980d804c06c6abb3dc01301b0200268ac04d159026d77b16279c004d62c3d900098b30131931a9ecef009813be801a8e001813000da00c00d800602600c013003013000018b30261a7e00c001b00322b000606c0194b25b00d3700327b001a2b03600c022b000602600c004c00c02600c04c0194b200180261a5e0064f600c2006c13ae00181b006d6f19300d2700327b0018f1803dc600d2d94b00601322b026d8b172e04c018b161ac00980194b25b026801802600c59846f0264018880980d809925813206c01a04c01a92c01a04ca00d43666f981e2e3c273c09803409a00c0999fc2be00606c0181300692c01813200d0d80280018b30030b3000c0d80302600d2580302680600d0d8000303600c0980332600c098034b600ca58000c00980018004c003001300686c8181e0062cc01804c000c002600180098033f67b6002ae00c01b026006c02606c0980307accd703600986638c30264f600c000d9e300d878c0191d8c9999e06c32fc7181b27b00603696c52c0d809800d804c06c09a2cc004c3c606c2f7c002603604c45604c0360261ec0d8130361ec0d87b000000059813078c3d80d87b02603604c03604c4560368130364f181b0f1803602664c0d8131e303652c00362cc06c9581b0000b3) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 10 48 0x90032e002004003a9d36090032e0020040071dc2400c02004007e9cb7090032e0020040071dc2400c0200400369c77090c100c0200400722c241e80300801001c8b090030080100112722c2400c0200400235c8b1dc2400c020c8010020771e8030a0020040071dc24104020040061dc241042800801001c7700c28008010003471dc2400c0200400129c7709003008012296471dc2400c020048a3a9df41dc2400c020048a71dc241e80300801229c7709003008012291274d8770900300801229c7709003008012283371dcfe0900300801229c7709003008012288d71dc2400c020048a445cb71dc2400c020048a71dc2400c0249001229c7709003008012283471dc2400c020048a361c777e42400c020048a71dc2400c020c801229c7709003008012280771dc240a40300801229c770900300801229f871dc2400c020048a2a9cad1dc2400c020048a71dc2400c020048a441c7709003008012289171dc2400c020048a7ddc777d82400c020048a71dc2400c020048a125c7709003008012290f71dc247d40300801229c7709003008010008a3aa1f41dc2400c020040022a0770900300801229f371dc2400c0200400245c77090030712e008007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1641 479 0 0x160003601306300b001809812618c00b0003624c00004c0581580036066006100980300026003004c327800606c10c0036009803600c04c02c0980b02b0006c018098000230001302300980304600c0980020461ec08c35801813006b32382180581306331f82180460360018013000606c0186b0060c60001a2b06b0f60360f604628c0998dc0d88b040986300980b0062160133e5c51800981ac0980300d6e04c3583302694c204c28c05813005801304a601604c000cac0598bcdd8098a305602601604c020705604c059bb05602c04c02c01309580b0009802c656005835781301604c02c0009862700302600c18c00c5980b0003002d41804c06c0005813003002c0181301606c00b12180b33604300058b3003002c84301640180581b0160079781b24601610c0d80b0630006c0184300300d805806c0058000d80301600c2180b20602c06c02c06b7bb84325610c05a10c31821bd7deae1ac018b30060035987c0043036031985c04300b0d601610c06c598018430060a6010c01606c0586b043036095863006d3d81b04ac01b00606c018433c9c0d9230161ac00586b183c0586b42301606c05843001600618c00580184301606c05843200b0c6001600c0580310580b0c69ec058256002ccd80301600c219e0e02c3180b20606c2181b0000606c0186b00b00602c18c00069ec00642c0180181c06c2cc00c3580581b0160c601b2560364f603600d00e10c0d93d803006d00602c40186b036863003016006c017fc0000c003601610c0584303602c00d92b03600d3d80d8010c0580bee001806c1ac0180b06300001900580300b0030b300316666c2cd08602c81b0002c3580b2560164f601600d08602c9ec018058036001600600b000001a430d641600c02c0184301b0860064ac0586b218c35802c00c2f78b30d614c9586b0069ec35853000c2180305980b003016006179c598630030b308603610c3580586300309583193d83180308600610c01b00602c0186b256063000c05802ef8000181b0000c10c0186b00b00602c18c0003006c10c00360f1f08606c0860061ac02c0d80b06300364ac06c9ec0d810c03602c00c10c00c0580000601b00308600c208680181ecbae00c06c0180d82184b0860061ac02c2180b0630162cc00c2192b00610c9ec2984300d8200c058000308603608600c0583180006001666c05802180d8002c5980180b2560164f602c08602c01a06c00d086000b000003005800c86b2e782180300b002e0860cc02180192b01610c86308602c4ee2cc2193d80304325600c2193d85308600b0c65c70160010c3580584300316600610c958030864f614c21802c0181b00610c0180b0061ac95863043000000c05800c0d8d9c9181b01308600608600604c0180b00610c8180301600c09801666c05802180d8002c59801802c9ec05810c0589580300b002600c058000c0098030160560001895800300360e0700019303600c0980da5b03652c01b19301b00604c018132db00606c01adb) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 10 48 0x1dc2400c024908a0e1c77090030088a0d03871dc2400c020c88a0e1c77090030088a7e03871dc2400c02228382a9cad1dc2400c022283871dc2400c02229100e1c77090030088a2443871dc2400c02228490e1c77090030088a0e14371dc2400c1f0088a0e1c770900300800228383aa0770907a00c020008a0e207709003008007e03871dc2400c020008a0e0aa82b47709003008000e1c770900300800229100e207709003008002443871dc2400c020008a1243881dc2400c024f4383a9c770907a00c024f43871dc2400c024f48d0e1cb71dc2400c024f43871dc2400c024f4340e1c770900300801000f00e207709003008010020071dc7f09002004000e1c7709003008010003849a0774502400c020040071dc2400c02004790e1c77090030080144c3871dc8c00c02004000e1cb70907a00c02004000e20770907c0080100038709003008005c0383a9c241e803008005c03871dc2400c027fc000e1c77090035a4020003871dc2456c03008000e1d3c09003008000e0ea74f0241e803008000e1c7709003008003743874f07709003008320003881dc2400c027f8000e1dfd1dc2400c020003871dc2454c020003861dc2400c027f0000e1dfb1dc2400c02000387
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1542 502 0 0x6c02c3580b0c606c0580d80303600c3d880d8b303602c006c1ac0180b0630017dc00034861ac82c018058030f60361ac00c9580b0d643186b005840186b0032f78b320d62cc3581b00061ec0186b00b00602c18c0000031401b006419e0be003648c0d80186b00b03602c18c00d87b125c01b0160061ac3180180b000300d905700000d07b400603600c06c00c3580586b0160c602c5980187b0360bae1ee2586de0f6200c0580030f60360d600c05831800001854b500601600e07f01f0f60361ac00c9580b0d643186b0162871661ac80306b0162e786b8b618783580d9000316600c01b00686b006a9602c00c9580b00643180060b3001b00602c0186b00618c0180b400d9000309ec00c5980306ee06c09923400c0da00604c95a4af0f640186b253813200c09c2b02600c002601600c058318003256000000c48c3da2580d80b00302618c00c05800064ac00c0360c7c00000c06e2592300980301600c00098030160c6000c95800000192b45980300b8b640c0d80b00d848c01b24606c0583581b0160c603600624600600d80580d802c06d0ac3192b0d602d0d618c1edf9e2ec3580316600c35c2b0f600e15803001ac01aa30d6e2c3581b0f606c00181b0061ac02c0180b063080185980006001ba6600c0588030d606d0c600602c00d8000003016000c0360d600c05831800035a60001adb0739230060a600c21833086066001b026006c058098058130160560006c5980d84300303742c3581ec06301ac04c6bf353848f0f606fc2b0c69cc098633e9c118031be7c0986325304618c099cb0c6026f7f08618cdac15863086a8c218330060a600608c19800008c3d82300604c01801302316601acd2e00c1180308606c3d806c04c0185300614c01853067f0003006c04c2ac018932000d3d800d3d803000d8131158130f1833780d816600d80981181304614601b0134038430360b301b06b00d8098030a600c298030a60cce0000df5e04c0188581b00602604600c1185181ece0062160030c9997c0982302608c098237af90b4561ac099f6e03580630cae2cc31816618c0985180d6018c598631e6e2cc3185982b06301600d813001b00099930004c02c958026a8c09835804c0d604c358000980b063002600cc98030000d8000980302600c026000c02614b000c000999302602c318004c0199300600d602606b03602c036123001b25606c06b00d802c06b32607b1930d664c3d81306b19303581b0f6006c04c02c0180b0630801859800c0980329600068ac1ac3d80d8132568c9804c000b01300301613d80300581300058098000b002600c0580302606c098005813005802602ca580b02600b0002614c02c0989ec04c02c0994b00b29604c14c098cac000b14b19584f602c002601600c05831800000030002600602c00000) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := rdLv WT 10 48 0x77090030008d0e11171dc2400c0244c3861dc2400c02001230e1cb71dc03008000e13971dc8c00c020003862dc7723003008000e1c770908c00c020003872dc2400c02000383a9cb70907a00c020003872dc77090030008d0e1c7709003008006c03872dc7709003490000e1c770900349c020003871dc2400c02000387b9c77090030080047c3871dc7a00c020c8000e1c7709003008002483872fc7709003008000e1c770907c008000e18770900351402000387090032e002000383a9c241e8032e0020003871dc2400c02000387e9c2400cb8008002343872dc2400cb8008000e1c7709003008000e0da71dc2430403008000e1c8b09003008000e0ea722c241e803008000e1c8b09003008002343872dc8b09003008000e1c8b1dc2400c020c8000e2077090030080081038722c77090032e002001c771e8030a0020003871dc2400c020010a0e1c7709003008000e20378087709003008000e1c7709003804020003871dc24104020003861dc2410428008000e1c7700c28008000d03871dc2400c0200038129c77090030088a0e0ea71dc241e8030088a0e1c77090030088a2343871dc2400c0222838445cb71dc2400c02228387
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1762 533 0 0x8db806c004c06c0988ac09800000b30260f181301b02601b02622b0261e3036337a19e0598006c018098058130160c601b2560368678b303616600c00d8131158130f1806e17e2cc0d82cc06c009801800980000032df80004c06c04d3e6a0004c0181300604c01935c0d8031bf813200c0990067cc0038bb91570360358033e64977333a16e3f5c00c456004c00c001300000060001322b01325604c05a04c3180099e04c01a2b00604c8030006b013035813016006c09800d8b30009824601b4560004d158006dc8099930268ac8cbf0af7e780098018b300980000c00004c0181300602c000018100000d80980581301618c0d80b003604c9581b00604c0181b0061ec03604c45604c3c6006e14e2cc0d82cc06c00030b7e04c0180b063000003004c0192b01600c8630400c2cc00000c08133e60005bf026231e7cc0bb0260d600734c0986b9a60358098f182cc01300b00602c18c05822cc0985980301ec09803d802df8004c06c002600c0d80302606c098000da2b081301e30c604c0000001660268a780d6018c657427c0b30c664c1acc981301b0260030169ec1ac0583180b00601600c02c9586b02cc0186b0261ae28e04c64c0d6c6c098030f186b0133261ae11e2cc3582cc1ac05803604c006c04c18c02c00601353b102618c01300b2560116f0260d604c01804c35813035800036002602c18c009a00600d802600180980306300316600130001820130060004c0060193c00db12c0d80180260003600c04c02c0980b06301604c00c04c01b0060009a9581301618c0009900600d602606b03602c036123001b25606c06b0360c6006c02c06c016036a5621ac3187b3274ac35801929c3d8130191c0d602606c00181b0061ac01831800604c000062cc06c40186b0130c600360003026000d1583587b01b07b0364ad31ba48c1ec91801803600c06c04c02c0980b06301604c00c0980d801913007b01b004c0d8b3036000409863001325604c05910fa160098e04c006b35b81303580164bf0130002c04c00ca02c2cc01801604c002c000d80264ac05813218c026006246006036013002c958013002c00980301600c0981b026001604c016a7600992b01604c8630004c803035813035d0b0813202c09802c0009a01604c4b78b602601604e2d80b2107c5b02600062f019580b01300b004c25602c001300b02600166af02600b0009803063003166004c6270001800b50600b0260360002c09801809801603602c1077006c9181b0160d606c05831801b400c01b00b01b00580daa58632561ac05a1ac3183dc2bea586b0062cc01a10e1ec80300187c35b8b0d606c3d81b000606c0186b00b00602c18c3efc20001800c0e0362cc0d80186b00b03602c18c281b423006200dd4b00602c40186b036863003016006c0005ff00181b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := rdLv WT 10 48 0x7709003844020040071dc2400c0200400841c7709153008010008d71dc2454c0200400445cb71dc2454c020040071dc2454c0249001001c7700c023bc011980071dc2400c02004661e5c7709003008011991371dc2400c02004660011381dc8c00c0200466001c771f0020c8011980071dc03558020c866001c7700c020c8010020f71dc2400e0e00801001c7709003008010020d71dc2400c0200400831c7700e0b008320040071dc2400c0200400829c770900300801001bb44607709003824020040071dc2400c0200400821c771fc24008010000a71de070900300801001c7709003008011e40a71dc8c00c0200400029c771e8030c8010000a709003009fc004003a9c7709003008010020671dc248140300801001dfb0907a00c020040071dc2400ddb008000e1c7709003008003c03871dc2400c02002000e1c771e803008000e0ea71dc7f090020003861dc7f0907a008000e1c777682400c020003871dc2400c0200038499c770907a00c020003849a0774502400c020003870900300800234383a9c241e803008002343871dc2400c023bc000e1c7709003008790e187709003008001e43871dc2400c021e48d0e1c7709003009ef234387
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1573 577 0 0x98031d602c00d8d81300302600c02600000c013000c004c02c0180b02b000030004cc2c002652c02c014cb0b0264f60ac0002601614601601365602c098a585315e604c9ec15802664c1004c058530160026029802614c15813116000132960160026cac0980b29604c29809ab3056000980302600d60c00329604c0030004c018004c01893200006000981b0004c11851800d80984316602610c5981300610c598002600c002600c42c098018230a300000c0264cc06c702601ac04c94c0260ebe06b03302600c64c35804c0180099930d60013296002600c02664c06c00981b004c018004c018eb004c00c09803009800019930003033006c013001b00602601604c058158003600c009800cc9801801300b00602c0ac0200616600c009803009803004d9d802600331b003000980030004c0181300602c000c2cc000cc984300610c00c03600c0980301600c0980305600c058330000664c00c013000c95800180980030002600c0980301600003127f0098630b2e0098498118004e699cb02610c0ac0004c00c00130000030004c0060002600c09803026055c0018004c00060004c0181300604c4bb80030204cf9800d60060bb0002734c3580098116026001b08602606b006013066004c00c0581580130060a606600604c0008c0992b02602d298118002608c01809811804c1181300608c018130008c000982302608c04c118130460004c01813006004c000000392b92301b01301b00603602602c018130160c602c09801804cb6e02e8078918006c058098058130160c602c09801813807801806c09801b001300d813001b02858036a1618c009a33063002683181350b233e04c4f7273c2b1c38138560c681323302610bc2b02718722be1ec031c4fca161ac09cd335f9a9e1cf0073f9dc58630026142c0013bc09a4bf0ac006b0130358016fc02600600098000000338b927c71c004ca8dffee2c0981b00602602c018130160c602c09801804cff7401b8b40270ac0580301603604c0181301604c3180b0c602d4ac3dc6fc0181300604cff70061ac0980d2e06b00b247f21f0003604c2006c0268ac0100130162cc02691bc85c00f604c03d804d15800980180b0630137c09900606b006026006b220260360264960004c0181300604c0181b00604c01a4b00604c803436001806c04c92c01a1b20ab99fcfbf0034f6280303600c0980349600c09a21803436000c0d80302600c0580302600c31803016000001804c003001300686c800c5980000c013000c004c019fb443015f0060001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := rdLv WT 10 48 0x770900300801290dd71dc2400c0288c01001d3c1dc2400c023bc0100213c1dc2400c020047971dc2400c0200400889c7709003008010022171dd5b00c020c801001d3c1e803008320040074f0771e803008320040081dc2400c020c801000dd81dc2400c0200400569c7709003008320040056a13c1dc241f0020040074f0770907c008320040084f07709003008320011881dc2400c0288001001c77090030080142d1371dc8c00c020050b001c7709003008010021f71dc241f0020050b001c7709003878020040071dc2400c0242c00375c77090030080087587709003870020040071dc2400c020040086dc773f82400cf30080100207709003008010021a71dc033cc0200400865c7700d03008010018770900340c020040071dc033cd0300801001c77090033cc010003471dc2400cf30c801001d3c1dc2400cf30080071dc2400cf300801001f381dc2400cf3008010004081dc2400c0200400861c770900300801001543620770900300832004005520770900300a170040071dc2400e1600801001c7709003008011e43071dc2400c0200400855c77090030080144c3071dc2400c0200400851c7723003008010003071dc2400c0284c01001c770900384802004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1420 597 0 0x6c3d806c0069ec00300d803466c01973201f7e0062cc01800d8098058130160ac0d80b0006c04c018b3006c3d80303600c03d81301604c06c2981ec06c0981b07b01b0f60000d80303600c2182581b0f60006c04c02c0180b02b000062cc400c2cc000664c00c009803016056010030b3006004cc9800980310b009a66e28c02600c02664c0986b0130c981ae6ce64c00d69978a30d604604c0358c981aca2ea9a0a31934a5cc9cc98030a600608c09a0cc4c980f63261ec0980d80980580301605602c09801802614c5983da10c3d8598030f610c35b3173261ecc9a2b01b20cc18d158a3456228c0988a30d60851802618c099f6e6ec158a3056a2b06b428c098234c3cdda2b06b0f603604c95a64c298000980b02b0000980316600d81300610c018006c001304604c45800d802180098030002600c1180311600001800001300604c0180b0018598000300130c6001306302b004c18c50f02695b82b0009800c05b1b01301605600130060130062cc0985301308b02600c21803012c7004c967800180008c000981b02606c04c06c04c08c0982308612c1181301b02601b01304606c0981b0f606c11a59e403612c0d843004c0002c00000c05adb002c0980d8000b02600600580302602c0180b00604d2df0160ac0181396b993016003004c01b1b02600c0581580001801300604c018004c00664c018cec000060136360004c06c009a4cca004c01813006013000218d8d9e00328381b00638f02695f80326606600c0980006004c99a004c00c9580b0264a60ac0002600c29804c018b302614c0260019803002600c098030098eb0001306cf003009b1b000018004c00cc9800c0130063ac0006009a3ac00004c01804c598130d64ac0980309fe04c2181310040d8004c03604c0583332602c098018098034a68b30c604c00c0130006000980302600c0580018598000c2188b00622c2180308600602c95aa0c0188b0130018430060009803016056000001806c0181300602c018130060ac0180b0000c013000c958001804c0180026006fcc4992a7400a604c218018130016616004c0016004c005801802606c0004cf182302694f8a3001304604c218598001300016006166000b003004c0180260cc009801885804e7d82302694b8a3001304606600600260163ac000b013003002c022c0980308600c0098002c009802c59801601300602c01813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := rdLv WT 10 48 0x1dcfe090032c0020040081dc2400c02004008a5c77090032c002004008a2077090030096b0040071dc2400cb00096b0040081dc2400cb0008010022781dc2400cb0004000d1c77090032c00200400362077090032c0320040071dc2400cb0008320040081dc2400cb00040001dc77090032c0020040001e0770902900cb00040071dc2400cb0008005c1c77090032c002004007ce077090032c0020040010207709003008010022671dc2400c02004b9591c770907a00c02004b971dc2400c02004b9449c7709003008012e43371dcfe09003008012e5c7709003008012e48d71dc2400c02490012e5c7709003008012e43471dc2400c02004b9361c777e42400c02004b971dc2400c020c8012e5c7709003008012e40771dc240a403008012e5c7709003008012e62571dc2400c02004b93fdc7709003008012e51571dc2400c02004b9725c7709003008012e62471dc2400c02004002e4d881dc2400c020c801000b981dc2400c02004b97cdd3c1fc241e8020040074f0771fc2400801001c2400c0200400374ea70907a00c0200400375c770900300801000dd0ce0770900300801000dd01e077090030095f0040071dc2400c0257c01000dd81dc245780300801000dd81dc2400c02004a46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1259 626 0 0x1880ba4782b01600da378630a600cc980b0006002600c9580b0064a60ac00000664c05d21c0d83580185340184004c00c058158013006004c018b302614c0198030260030160d604c358030a60034b618c058318030a602c00604c00664c00301b0d600c18c758000604c05a06c1ac01853401a0d680300b00d81ac8630d60160260060262cce4e1ac9581ac5171cf80064ad01604c359c9c0185300b01300302671f14639701b0d618c00c25606300302618ce3e02c0185303600c1ac95818c01885800602c06c0006001301b004d307006101332602c1980180b4018b30c6d4c00c1580181b000303600c0980301600c0980305600c05800185980180360505c059ab046000b400c00b210c058858030000464ac408c10c08c3580304600c006b38b802181b00633878218002300308600c218230086046002c358e0e02c358046002c00c31800b00308600046001600c540f01618d3d80b04ac0059ab00602c018434fdc0586303610c0d8000303600c358058030160c6026fe00621600c000d80584301610c0d80b00364ac0d8034f6036010c0580dfe006c1ac0180b06300001811802c01800b35682301621606c000b0d602c9580593d80580342180b10b00601600d8005801802c00006835a00c02c0184301b0860064ac0586b218c3580580dee6ef06b2561ac01a7b06b00308600c2180b006018cdce10c06c2186b00b0c600612b06327b06300610c00c21803600c058030d64ac0c600180b00001802cd580b00602301b0005a006005821acdbe04600c02c10c8584306602180192b01610c86308602d00301ac01618cdae02c00861ac02c21880180c600b006c01843003003600c358058030160c6000030360003010c0180b00610c0184300602c00c9580193d803008642c01a7b08600608600602c95aa0c01a7b00610c0184300610c018130059ab01600c046036000b400c00b04301621600c000460f60461ac1186b0130460359cb0430461ac0001183d8118130461ec11cdbc04c08c098630460f672c158118430461ec06cc980d805800dcedc85806c3d8006e78e64c1ecc9cd9c07b19307b00b0f602300f73af0860f610d29604c02e74e0ac0181301600ca58018139cf82b00614c11804cc9800980192b01604c94c1580098030099930261ac098b302600c098530198030261eca5a64c0185300301604e71e0cc2980329602c00c31ce1c15843406d04301b0868cd973006c0199b4d7c8032e60007df93d801808600c2180308600c21803086089ec0181b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := rdLv WT 10 48 0x770907c008010009272fc770907c00801001c7709003008002351872dc770900300800461c771e803008320011871dc2400c0200092461cbf1dc2400c020011871dc241f00200118645c7709003008320011881dc2400c020c8bb461c770907c0080100118745c7709003008320040081dc2400c020c8012edc7709003558020008d72dc770900355802001c771e803558020c80071dc035589000832001c7709003558020009272fc770900355802001c770907c5580200187709003558020040024a0770907c558020040071dc2400d5600800461c77090030080144d7071dc8c00c02004005c1c7a00c020c8010017071dc241f002004005c1c77090038b8020040071dc0300832005ff001c2400d6900801000ea70907a00d6900801001c7709003008010022d71dc2400e2c00801001c771fc2400801000a771dc2400c020047929dc770907c00801000a771dc2400c0200400414a781dc2400c0241001001c77090035a402000a771dcb2090020040061dcb20911600801001c7745803008320040071de2b0900300801001c7709003008010022a71dc2400cb0008010016481dc241e8032c0020040081dc2400cb0008010011281dc2400cb000801000338
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1725 661 0 0x8099e3013022b0262adc7df16604c22b002678c0ac0098631bb0268b30261660ac04c456082026028c00130a3004c5182b02628c013000c01300b00602c18c20061660000031158557c00980180098000000c10267cc002abe04c555cf980981981306b0060139a604c06b0660263c60b3004c02c0180b06301608b302616600c07b009803d8040026036001300606c0181303604c0001b456102603c618c09800000059833013553c06b00c603eb95470598330c68ac1ac3d80d83d81b2569f3c45a430d641600c02c0187b01b0d60064ac0586b218c35802c200c3580187c7166a7b835819a2b0d604d30f01ac03183eb8b30c60b306618c0985180d6018c059863153716618c2cc15831a2b06b0f60360f604628c099f3c0d88b4861ac82c0180580308603610c00c9580b0d643186b00580187c71660d64aca7b835800610c018358330130a604c0180260598004c3c6029804d16604c2cc19802664c2a2e004c14c09805302600c0004c2983302622c08133e606b0004d34c3580a8b813150f3e60d60260660099930d60263261ac000994b15073d6026c6c358026019804c78c3581345604c0598004c3c604c3582981304598130b3066008004c22c04c3585306b02606c0004c4583302622c09a2b08130f181311580986b37604c8ac1ad0261e30d6000000000598330261ac04d1586b02606c1ac14c09a9ed1586b02614603af8359e302b0d60b30130d66ec09915806b0f186b0002cc1986b3260d664c0980d81300180b6360d602c18c0580300b00600b2561ac0b30061ac0984580994b0d600c298130061e30d60b30261ac14c3591661ac2cc19835804c00d8000981b02606c098006c0981b0004c01802601b000981b02606c098006c00c002653bebd802600c01332604c3580980322b0004c5161009863000133c6056004c5181340ac0000980b02606c001316600d804cc980d80303600c000999301b00981b009993002600ca580980180b000d80999300d800099930131d600001304602619308604c003326006004c0180b02b00003004cc980260064ac05813253056000980301316604c0181304601332604c3581980302608c3581300633a78230f60008c04c11d2bc09943708608cdac1581181b0f600604c000181b00604c2ac018932026fe0067e60031461ac0980c67470efc51863a638130c64561ac018c5981328cf45f0a03cf5c3185982b0631db84306610c0cc1ad02603604c018058130160560160060260359cfc04c018b30d614c5271d780308600c218004c4c1c28ae00181180b002600b002604a6533c0980019580b39b9cb01328f8118e9c09805604c02c09844e0ac0980b3960ac0581300580264ac05800130005804c118098058102694c004c01885804c86302602c0d600c1cbc0986b02600c066004c02c00c858005801802c00001802d51804c06c0005813003002c0181300b51dc0980b3bb80180b480325681302302600c1180302608c3582300604c3582b04604c3182300302608c0180b06b026016006063) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := rdLv WT 10 48 0x770900300801000ca71dc2400c02001763a9d361dc2400c020017671dc2400c02001760cdcb71dc2400c020017671dc2400c0200176101c7709003009245d17671dc2400c02490015d1c77090035d402000ea74d877090035d402001c77090035d4020003372dc77090035d402001c77090035d4020017671dc2400c02004790d1c7709003008010023371dc8c00c02004000d1c77090bd0080100187709003008013318770900300801000cc71dc03008ef004000d1c77090bd008010003471dc2400c02004cc0d1c7709232008010003471dc2400c02005190d1c771fc020c8010018771fc7a008320040071dc7a00c32004005cdc777687a00c320040071ddda00c020c801001c772307a00c020040071e8030083200400235c7709003008320047972dc7a00c020c801001c7709003008011f587709003008010007d71e8030083200400249c7709003008320047d71dc248c4020040061dc2400c020063061dc8c00c020040061dc8c00c020c801001cbf1e803008320040071dc248bc020040061dc03008320040047dc771e87c008010018770907c008010008d72dc770907c00801001c771e87c00832004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 2050 691 0 0x1301b00002606c0981b02608db8bdf01b02600c0d80301301b00002602c0ac0001b00684302616600c02602c00d813001b004c05831801308600600d801604c058012618c0181300604c0181b00610c0d8930001b01300b004c0581300b01300b004c016004c0580181300580311582004c00c004c000000602c00c0585983181301b01300b02600604c00c0980b018c001b00b08602c2181b01606c021966701b086000d80584301610c0d80b00364acb3380d8010c04c0003601304981315600d801308609604c12603600930ab00006c2580d84303624c02624c098a5804c058c98004c558130f6036004c21825804cc982004c06c09806c098030002606c01301b02606c0981b02601b01300b02602c3181b01601b00302600c0980303600c21806c04c2ac09878c006c09a10c0d85984b01b0098171e006004c0189300692c0000606600d802600d80301300b02602c0ac001b006004c0b87000d158004c00c5981300304614600006002603602624c1580132532b9e04c0181300604c03602600c298030a605646bcb7f003155c4e604c0cc0181300ac000300260360261560004c0181300604c03602600c298030a600c2991a72ddc00606c0181303300604c0184300610c0000606c0181303300604c0184300610c000181b00604c0180b00604c0182b00602c0003004c172e003013000d1580062cc098018098174e0030573c098031260560000602605cf801801300624c01a4b00003013000664c00c0098032960560000301603ff801801300602c18c0000c04cf9a53002692980135567d298132530130d736f02692986b93f8138cf96dea0f3fb9efcab7aa4e1ac2a7951c198f3c098334a6424706604c00f70661ac04cf9858dc0004d5bf0461627004c01ac2d9c0986b00198130408c0026046013046004c10d6000000982302608c04c11802600c04c01ac18009803002600c0056fc0993ec408c0004c1181302300982302600c11803000995b73e604f38f3e00273ec04c64ec3e2ec080990d80026006fcc56bd0d802600c273c79755dc09803a978130a60018430060013011813b06004d5a7146013193137e3c782ec099139812640991560009843604c0f602615604c4990f604e32e1ed2fe76f02604301308612c0984b08612c2181308612c0984b08612c21819a859810c04c2184b02612c2184b08604c2184b02612c2184b08604c0d80302600c02c0980b02b01604c00c0980308612c0180026565cf98161e04c35800260d75e70660404c86c00099158f436092c2bbc7e7559c0987ba8fa9fe02692c0984309604c085800460004c0d81303604c03602604604c1181581b02cc0d80980d80981181301582302603604c0d88b05606c0004604c0b3001303604c0d81300d80981181304606c4581b02cc0d80980d80981181304610c1982302603604c0d84306606c04c04fb208c000980302600c09806c04c08c0182300614c2df92ee006042c0980304600c0980314600c1180006159f02694c00130039f608c09ab0e28c013006138e04c35aabe04c01d45c09853006600c00004d57f14602606b15ce04c3580cc01304982b0131260ac000989302b02607b01ac03180b30260860ac0981982b0260158130860ac0982b0860ac218026267c00c04c0180980194a600321604c001915813051809a7cd146adb95a700263e6146a778134cbc5180d604cf985186b02718f0d696f3b380994fc518331e3813006628c199f30bb06604c0ef0661ac404cf1802612ae3ab8b300099e302b0098631bb0268b30261660ac04c45615870404c0518004c11809851802628c158131460409a5302b2e2afe0561c0987cc04c06b0acf026555ca878358019813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := rdLv WT 10 48 0x77090030080144e3d71dc2400c02005138f1c77090030080144e3b71dc2400c026011361dc2400c020058044dc77090030097f44d877090030097f0051371dc2400c026023a61dc2400c02005808e9c7723003008010011271dc8c00c02004008e5c7723002004002998771d88c008010018771d88c00c020040071dc8c00c020040047dc777688c00c020040071dc8c00c020040001dc772302900c020040071dc8c00c02004008e1c7723003008010023771dd062300300801001c7723003008018d80071dc8c00c0200400015c772304300c020040071dc8c00c02004002c5c772300300801000b371dc8c00c0200400101cb71dc76230020040071dc76090020040061dc760908c00801001c770900300801000b172dc771d82400801001cb72307a00c020040072dc7f0907a00801001cb709003008010012672dc771fc2400801001c7723003008010008d72dc7709003008011e5cb7090030080144d87723003008010023571dc03008018d0004e5c7723003008018d00070907a00c02004006c1c7709003004003298b723003009240040070900300801000ca62dc2400c0200400329c772300300924004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1990 720 0 0xb304608608c0980d80981185184302603604c0d84581b02305988b04316610c5984303608606c0980d80981181304614608c0980d8458430003610c03602604604c11851800d82181b0001181302cc004c0d81303604c03602604604c1181b11606c0b303602603602604604c1185182302603604c0d845800d80981181304606c458003602604604c1181b116000d84580d84581b0001181302cc004c0d81303604c03602604604c1181b11606c0b303602603602604604c1185182302603604c0d845800d80981181304606c458003602604604c1181b116000d84580d84581b000118001300604c0181300d80981180304600c4580302cc00606c0181300608c0181300628c018230001803602604600c11803116000d80981180304605600000302300130460013036004c0181304600c11801813008c004c1181304604c0aeb823002600c0982300608c00c00004c08c04c08c04e40e1ad96e8370132bb811901c098047e0cc09821e0cc358575c009f60660118134a62b7e04d3ec118026811809a532b3e02604604d0230d604c08c04e3fe1ad95e82f0132b78118ffc0983304656d72d9e08dc19813041c1986b0001180273ec02300604c0181325304614604c298118030461468fbb29c118fdc018ad8e08c51833046013031fc0034560130073ec11803228c0100310b0060004c00c0004c000030098230098018098a30002600c02680302642982ec00c0980d80302600c118031f314602600182300000601300600983300260073ec11813228c004c118198018130230030098000e7d8130062160011a7d84080188580300002300604c0180098030260530463ef00608c0186b000980300098039f608c01914600000c0d600608c000601b01302300614c0000604c06c04c08c09cfb14600302600c09808c0182305308b1f38030a600d123dec770231ef81306604c00c0260004604c00c098030460cc018242b3813066004c0180986b066009801cfb04604c8a300130060a600c118139f628e3cec6f10b04600608c0980d80981181300302600604c018298030004604d2985adc0460013046009811802604604c1181304604c02b7e04a6004c094cacf80981180630260460271d70c6c67413809957c08c7ae04c094c08c66e04c22f05604c0ff05618c0046004c9582300004c08c04c08c02608c04c08c04c08c09811c73d8ae013003009810b0004602c0980180b00608c1980302600118134a615d70b5b808c002608c013023004c08c0982302608c098456020460004c1180982302608c09a5300046004c11800982301304604c11813008c10e38ec4700002600118134a6162700013046009811802604604c1180009860b800c004c018230a3016a700310b006082004c00c004c0303c000300858004604c858b3002600c0980302600301302300608c0188b00605980301300301302302608c28c1181300302600c22c018000260030002600c098030260000c0013002c0000300000001300608c0185300000c0267760002610c8580098c980002302601b01302302608c0d88b03604c06c04c08c0982308612c1181b08612c0d8002608c28c01b026842c2580b4780098301c00c04c006115801300604c018098030a600c298030a600c022b00604c1e30000c0130f18003600d0598030268ac1009801813005f7800300026803000000981b02606c0980be716772cde00d81300606c01813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := rdLv WT 10 48 0x1dc2400c0200479905c7709003008011e58e71de4309003008011e5c7709003008011e50071dc2400c02004794a1c770918a00c020047971dc2400c02004793d9c7709003008011e58771dc2400c0200479615c7709003009830047971dc2400c0200479909c2400c02004001e4ea70907a00c02004001e5c7709003008011e5f371dc2400c0200400905c2400c0200479234ea71dc2400c023bc011e5c778fc2400c020047971dc2400c020063e1e5c770900300a40004797090030080100079234ea81dc2400c023bc010007981de3f090030080100079809003008017bc8d3a9c7709003008ef005ef71dc2400c020063e7bdc771fc240080100111709003008011e48d445c2400c02004003288d71dc2400c0200479445c770907a00c026000071dc2400c0260000449c7709003009800003371dc2400c0260000235c7709003009800004071dc241e8030097f001c77090030097f0011271dc2400c025fc000cdc77090030097f0008d71dc2400c025fd80001c770907a00c020051371dc2400c0200513449c77090030080144c337090030080144c8d61dc2400c0200513235c77090030080144c0571dc2410c030080144dc77090030080144dd77
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1645 744 0 0x4c0006004c0189320000c11258130030269cc5dfc10c09801893210c098018130060a600c04c01bf30360069cc15612c10d0031260000018130061000980301308778f004c00c499002600c14c210e45ecff12604302603602615604c00c098018130060a604342580303600c0980315600c0982180000189300606c2180180260030b303600d02600c8ab0031264000301b0960364003003602615600c4990000684300304300610c000606c0181300610c0181300610c018430000d09600df981b0034e604c00c55803026401893000c12c01853000c12c8000606c218001806c04c2ac0189320000e43ecf702615604c46b02603604c11721606c02c06c22c04c218021610cfec10c2ee42ecef02610c25813009610c2584302610c2581309610c25843004612c2184b0558437e624b02600604d398410c0983f308604c00c098030530060264e604300098000c0098030160560000d3980060009c6b593001b02642c00984300269cc0262ac016700260930262ac009803004c0185315fc09800c2180302ce0264e6009a7300261560262ac002600c29801804c0184300604c00c0d87b0003602600c298030a600c2980000180d87b003602600c298030a600c2980060260000310b026010c8595fc0980308600c0983300180b00604c8582180308600c0980301600c09801802600d859c85801308600262ac0098126056004c01802600c29800cc01813000d8098030a600c29815800000c04c04600982301304604c0118004eede18c09aebe72c04ee9e10c099b582b002600c86c0018004ee8e00c5ddc00132e8e00c004c01878c0200616600c00260066f80d801813036004c21b1767175703604c01d9fc218133f30060260004604c9588118000982302608c09811804c1181300608c0180980b0098230130460013036004c0181304600c11801804c02c004c0580130058013001600600980001802601600c0583180400c016602c00c0581301b01300b02600604c00c0630060001181329620460002608c0d809811804c1180981181302301301b0130460013036004c0d81304604c1181304604c023001304604c0046004c0d81304604c1181304600026000d8004c11851800d8134598130598003600c04c02c0980b0630006c04c08c0982303622c01b00980311600c06c22c0d800118133c620460002608c09811804c1180982302604604c08c0098230130460013036004c0d81304604c1181304604c0230004c118130011801303604c1181304604c118130001158033c600c2d8030000016600c02600c3c600c42c001a0b3086002603604c216003601300603602606c004c11851800dacfe10c098598430133c628c01b046000d809811813116001b08616606c0980d80981181301b0b622c0d81303604c04606c3c622c598458430268ac00098430130862cc004c11851801303611604c11813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := rdLv WT 10 42 0x770900300800934ea71dc2400e4c008003a9c7709003008010024b71dc7a00c0292801001c771fc2400801000be71dc7f0900243801001c771fc24008010010d71dc7f09002004f1001c771fc24008010008971dc7f1e80200400925c7709003008016758771fc24008010017371dc241e8030099e001c770907a00c023800071dc241e80300801675c7709003008010024871dc7f7682400801001c771fc24008010011e71dc241e8035ec020040081dc241e803008012f1c771fe47090020040071dc2400e4600801001c771fc24008010012670900300801000f0235c2400c02004002352671dc2400c02004004a9c7709003008ef9000100202400c02004793a987709003008011e4ea77d07709003008011e5c241e803008011e59361dc2400c020047971dc2400c02004790cdc773f82400c020047971dc2400c0200479361c777e42400c020047971dc2400c020047901dc770902900c020047971dc2400c0200479915c779102400c020047971dc2400c0200479015c770904300c02004797
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 802) (nx := stop_x_6) (rdH 225 8 10 1572 770 0 0x980b003604c006c0130160c6004c5580180360130006c01300d805581315600d801315604c55800980030004c0181300602c0001800026216004c0006c09929808c0982302694ecbf27777396dc4981302308131264a608c498130318e586308605610c026046013012604c04a624c204c31a04ce58b5e02610c158134a764702300c672cb4e24ce586302604604c18c098118098930c604c08c218158430160c624d2986b02300c68ef0260460630260460264167c3d847c3182b0860ac21a53b1fc9bddbe58704601581182182b0860ac0981181302b02604602610c1581305610c158430046002608c04c1181304604c24180026000001e30130230130230261e30460000002cc218046026023163700982301304604d29800230134a60013c77863026c739cb013c6f8430266d60ac000230264ac408c0004c1181304604c08c02608c0980304600c098001181329620460b1780098019304602608c04c08c09800118133c620460002608c09811804c1180982302604600980030004c0181300602c00030004604d298589c0118002604601304602604604c1186b02618c0230260c68df0461ed298000230130478d7026633c2182336b0560464ad02604604c0182300604d2981186b04600c0130d60002325620460860461ac018230060035a35c010c004600d604604c1186b01180359cb0461ec1581184301b00604c0180b00604c0182b00602c0003004c0034e60006004610c08c19843497dd3e0469cc09833023004cdac000230130460cc098330460cc1192576d380980d843216009842c0219c1c93db2e009823021804c0218331572476af804c06c04c0580180b02b01604c00c058030860cc0180987b03600c04c0180b0030a604c2ac00981b02606c04c2ac09c6b607c91f9aae06c04c2ac09afbf7d78d604c06c09af4f79f0364e615604c558003604c55813156009a7300980d813000d8026036013049813156000d8030860060b38001301b026001b00980303600c09859d39b18e04d8b715604c27312662bcb0f8026126c3780985580f6126c0b87b0272370f6d4f43f80984309604c02584309610c0984309604c2584309610c12603604c0d8024c2ac0001b00606c0184303624c402624c0c038004c5580130060a600c21801813215606d3982015601312604c498049614c018530078277e649600c218030862aefde2013156009803009801a730804c018436013401813214c098034218133f300610260069cc00260060026000060131260130031a1e04d09e7e60009803009a00c0990a604c01843003026406c018130062ac0181324b013000c49806838000c06c3d80181300069cc206c00c2980312648408400604d03614c0da7302ac00d05312600c09803004c0181302980308600c2181b0f6fcd003126000300d8098558030a60000350260360262ac29813003002980312605300610c01843bdb853) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13 ++ stop_d_7_14 ++ stop_d_7_15 ++ stop_d_7_16 ++ stop_d_7_17 ++ stop_d_7_18 ++ stop_d_7_19 ++ stop_d_7_20 ++ stop_d_7_21 ++ stop_d_7_22)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1098 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 10 48 0x770900300801000122360b71dc2400c020040004a07709003008010001229e077090030080142c0004a07709003008011980004a07709003008000483871dc2400c02004000483881dc2400c1c00800049c7709003008010487371dc2400c02004003adc770900300801000123ae07709003008010024e76d4770900300801001db51dc2400c020040004a07709003008010013171dc2400c02004006a9c770900300801001a971dc2400c02000f261dc2400c02000123c9c770900300801000123ca077090030081000187709003008100001271dc2400c0200412011c770900300801000193aa0770907a00c02004000660770900300801000192360770900300801000194460b71dc2400c02004000660770900300924004000660770900300801000190d207709003008320040006607709003008000643871dc2400c0200487065c7709003008012bc1971dc2400c0200412065c7709003009a60040073a0770900300801001c7709003009a30040071dc2400c0205c01001c770900307c020040071dc2400c0200400018ea81dc241e803008010000681dc2400c02004000188d81dc2400c02004000191182dc7709003008010000681dc2400c02490010000681dc2400c02004000183481dc2400c020c801000068
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4360 0 0 0x73e04c0000c59813003166002600c09803026057e0277000c004c01878c0063e00616600321600622b040098018009800edc048e00c2cc00c1cb81300006fcc0062cc098018b3001300604c0181302b701378006026000c38f0360000606c0187b00602c0186b00618c0180b0032560064f6000c8580302645600cf1a0d80400c2cc0062cc0188588018b300300980300098033c66c600c5984003070e04c00400c598018001300604c0180b0032560064f60062560062cc400c59800c004c018004c019e33ab000301300400c598018001300604c0180b0032560063260062560062cc00cc98018b300180130f181311581300006fe00001660d1c05fe0115803c6005980302640188ac01878c0193d905980189ec018130069ec0188ac01878c0189ec00606c003fc01859800606c0187b00602c0186b00618c0180b00325600613d8030b3000c098858031158030f1800cf003027b003004c3c604c45604c0027b078c222b003c600c09a7b16606ee0004f6001660cfc05ee11585981332600f18598138469ec016600c88130d4c0d80992591001303604c0d813203680992581343606d3d8903604d39864e05de04d3982e700985be10d81310b02615781b04ce9ec16606c099258131a99048e500d89ec06d398247065e18fa10c099139812602615604c018b302600c59801300604c0181303d80985580312600d85890032730000127800f73f30030b3204c758031d64e600c958934a600d2989325600c5993980321600c5980325600ca580329600c958035f9a730060b3139804098000616604c00c59800980302600c0981538097c049e00c004c01878c00801859800c8580180008c098166002606c0981b02601b01302302608c0d88b03605981b0260000042c45616604c75803c602cc09b132560b30269eca58202cc098eb0210b102694c10b0064ac00230269cc10b0062cc00c598130062cc00980302600c0994b042c0192b006c04c08c0182300622c480180010b02600c1180302600c21803046000180013003026000091c0185980190260000d39800c0b3001300604c01813029f012b8006004c00000f181303d8098558130f187b016604c9cc000001de16612c21a731158598131d600f180b3026c4c9582cc09a7b296016610c01323981311580130062cc0980316604c0181300602600d6980d600cf18035a600c22b0032002398033c64560039d1cc00d1581321600c858134e6045694c4564ac22b0063ac018b30064ac0194b00652c0192b22b0060b347300260000078c04c35a8301ac09878c35804000001be1660cc21a730b302642c22b16604da9813c6016604d8992b0598134f652c0598515a108c8ac95a422b1660008462cc9581660006264ad3d81898b3256009878c0988ac09800100000b321008ac01e3002cc01813200c45600c3c600c0416600627b00604c01a7b00622b0061e3000606c0035c01859800606c0187b00602c0186b00618c0180b027b00616600181310b00622b0061e300067801859800ca5801932683c3193296922b193078c5984f60c982962cd898000004f6009878c0988ac000980302600c0993d80302645600c0983c601000059813d859801a108ac2cc099930078c0598036269ec0b3006004c06c0988ac000980302600c09806c04c0185300614c01853006020456000010000b30034f61660069ec2cc018c9810f8063c4580bf88583590b041c0d81981b10b08b03664c22c0981181304614608c0980d81303303608b0432968c622c5980188b0060a600d08622c9ec0188b08652c2188580302680310b08604c10c64c10c458436d664c2194b08652d086dac10c1d73260d380316600c21800c399301770430d610d3d8022e10ca8c2186b02181332608608cc98218130230269cc0980329608682300652c10c1192982302610c06f0260cc2086000c05bc21801843000181b00604c0184300604c0184300610c001808600d19300652cfcc020064f60032960069cc400ca5810c0b3045813702cc4581b02603602604604c1185182302603608b01b003464c4594b413116086c4c22c52c22c01a10c4593d80311610ca58430b300604d00616604599300664c488b5d980194b000c218000d3d8200602ce22c04bc0400c10b00329600303600c0980304600c098030a600c1180006043001a32610ca59ad80b3086c4c2180329610c29810c5984316610d3d801de08606c10c0d81301b0130ab02635b08602cc0980329608681b0062cc10c2584301b326000cc9800c15f06b000181b00604c0185300604c0185300614c000308611600c598032968e60100327b00194b00670034560060c9ae6cc980319300610c22c218018a58b9b16652c64c00c2cc32614d898b300652c598530b3055c1ac2cd3d86b00610c0181be1ac2186b0330d604cc9813e01fc0980311580302678c94cf180b302600ca58b30868b30062cc098430330d6264d08463264ac018b30062cc018b30062cc018b30062cc014f0024e0003fc05b8025c9ec2980ee00d158534564f614c21180325614c5993d80384600c5980300c4c64c12b14b189813d801859803086845a10c06a63565ed08644584346ad1a997b0000813d921610c85822e10c8584321610d21610c8581de10c9590b013d8430858000027a7b08621622c9584321610d8990b4f60861930860d4c1930d650861930d63532d600043261ad084327b0eb0863ac21a3ac218eb037c2192b1d600023c0000023819325610c758439063acc9821933610c1a98cd9730062cc018430062cc018b30062cc018b300024f60068421a00c2180342180308600c218200021c00000dc013d803626a7b00300261160261560004c0181300614b204c758031d64e600c9588b4a600d2988b25600c5993990062cc0180004000000013d80316600c95800310b0363ac42c018eb2008d29821600c9580023410b0062cc00d8030464018a300608c0000024f600608580316600d8980004042c2000c0131d58130c98013193102600c0980302664c0990b00642c09a7301934a619325600671930062cc01800040000027b00652c00316632600c59803256000c0130f1813115801300619301300604c018134e616600c85845616600c75803c602cc04c0185301300614c0185300614c0180b32960b3006c4c5989ec5994b00000002cc00199301b42118c994b4e600c8581b21600d3981b4018c98eb006a4ac84694c018a5803600c32600c5980316600c29600d8030a600c29803029642325600c0b300652c01c230010204f62cc0192b0062cc01b134029ec2cc00c5980301b016001b00b6c06c42c06c04c08c098230a3000d88b03601610c0d80b0630006c018430030364ac0188581b0269ec0d88580302602c06c0160366d610c958430168430c6086007c9b0d600c59803001ad51808600c06b0669cc10c11aa30430130230269ec10c958230069ec10c9581300608c94c11813086a8c0983302181b08606c0000601b0130ab00624c01b0b0000c06c0186b00b00602c18c020064f60032560069ec00d3d80192b0001b0b300d809811813046146001b11606c00c3580581b0160c601b2560364f603600d08606c9ec0180d92b00616606c09a7b03616600dc9b00602c40186b036863003016006c000001a7b003042c00c95801b01302300608c28c00030006c02c2180b08606c05801b25606c01a7b01b008601b08601b0130ab02624c0dab303602cc06c9581b0069ec06c59806c10c0d80b0006b4c000c0360358033c64a600d15800d69800180360d600c0583180000c95801a7b0034560064ac00e4d86b39b00601600c2180d84300325602c3590c61ac02c035a831660d64ac358034f60d600610c0180d60cc0986b5060358133c64a61ac5981306b5062cc3585983592b0d600d3d835805986b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 10 48 0x1dc2400c02004871cdc770900300801000af2360770900300801000af4460b71dc2400c02004002be0770900300924004002be0770900300801000af29e077090030080142c002be07709003008002bc3871dc2400c02004002bc3881dc2400c1c008002bdc7709003008011c8002be07709003008012bc7371dc2400c0200400391c770900300801001d071dc2400c02004002bdd08738770900300801001c770900300801000e371dc2400c02004002bce381dc2400c02004002a5c770900300801000af706077090033e4020040071dc2400c02004002bda981dc2400c02004002be5181dc2400c0200400010ea81dc241e803008010000481dc2400c02004002340482dc7709003008010000481dc2400c02004000d00481dc2400c0200400010a781dc2400c020050b0000481dc2400c02004660000481dc2400c0200038011c7709003008010003801207709003070020000471dc2400c0200487011c7709003008012bc0471dc2400e5000801001c770900300801000f671dc2400c0200400010f68710770900300801001c770900300801001c371dc2400c0200400011c381dc2400cf400801001c770900300801001c171dc2400c0200400011c181dc2400c02004000124f81dc2400c0200400048ea81dc241e80300801000128
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4311 128 0 0x42c139842c0118134e610b001303604c0d81310b13980981181304606c458903604c10b09cc042c273000010b201b13d80da7b10b0860267e6002639f821801300602610df986cf009a7301307e6004c018298218004da9929804c358c9908604c3ac1988098eb02600c75809a73009a2b00013004dc5980098230a3002606c22c098230009b53253009a1ac0993d9930134218130eb066204c2cc04c758130b3004c7582004c42c099d98004c42c04bf02610c7581cdc42c00980302604bc858eb0132160263ac404c42c0d2e02600608c28c00980305300608c04d1580009b53253010261ad3d813326002610c04c8218eb010c5980260d6c0980b310131d60262cc04c0d95982181341b026035a7b1cbc10b00602c143c8583587b01b0d600602c18c058cce006035802c8580d604da992986b0261ad026210c35875833106b1d61ac018eb0d621604c019b1804c3580026d4c94c01306b0e4e08602600c02c0180983590431d604c1980130030160c60260060358031d620263ac04c9580980b00260211a2b0002601c7d08c5981316604d158005074231661b9c36386a70d1e04c04232064ac098cbe2cc81843f02631b8c5e40c09822b026406b0264230d627b48462cc35a04c9590d64ac09a118130d69ec06b0269ec35a7b0d613d86b02638ba7b00602c13fd3d81270d68461ac5986b0f60361ac00c0583180b195c5986b0c4e00c1ac9583584f60d64ac0181300b0262160358136a64a61acc986b01342186b0eb06620d63ac358031d60d64ac09803004c03c332604c00027b004c2698131e18134f708c1c3c9ec5981316604cc9800013dc9ec5986df0d7e1a7c34381300f0c7d94b026027b0262cc21b861f0262cc09864c09a2b00986b0004da9929804e1186b00980300b0060260d64098431d604c1980130030160c602c598185c02600c14c018b310131d60262cc04c02c2d18130035304644004c6a6026811a02604604cd4d3d8232a9ec09a731d60263ac09a7302621604c118131d6193c05be04c758131d604c3ac11a04c1d768c008c09897e08d409a13d8234e604c758239063aed184302603ac09840b0758ab0002640b02607b0130ab02624c3db030f604d0f6b030264e600004ef0023e1d612c21a73007581316604c958758134a61d604c5987590262cc0992b0eb02652c3ac09c83001d604c0004604d085800981b02606c09806c04c08c0982303622c481b01301b01302302608c2183304604c06c0981b0860cc0d8758136d642c0992b10b02694c42c098b310b204c5981325621604ca5810b06604c758013006602610c075801304614600980d604c11804db5809b53253004c06b0272ac198134e604c2160001d604d2981d606c9580980d813040eb0262cc000981b02606c0994b03ac0d92b006c04c08c0982303622c481b0260003ac04c08c098230a304604c06c0981b08b036013006d62ac09a73100131b581303d80d604c4986b5461ac09a1ad54604c9cc0002738011736b06610c3ac098858136a64ad398934a604d4a69cc4992b0262cc9cc81316604c9586b29604ca586b25604db5a7306604c758013006602610c3ac0263ac01312604c758026035819804c858099a9813294c00980d604ed183302642c004c0f181d6004c75803c604caeb0260eb0260f1920200000043c0b353982cc09a42c0075803c602cc09b132560b30269eca582cc09c83001660263ac002600c04c21833004c1d604c7581303ac02600c14c0cc0098b30136a64a60260358134560cc098b3000980d81301d600c858758034e6001d600d29875803256004c07581300604c018131d71cc01b01300614c0185300614c0194b03ac0192b1524018000000eb000604c75804c019809843066002678c098eb0262cc0263ac0980d6066004e398099a9813294c02643581327b0d602766c198138e60131d600980300b00602610c19802600602c18c0098eb0060263ac35813016004d3d809b53253004c1ac0999306604ca580981b1d6000d82ab885804c1981b026216047f01b02604604c118518006c09806c2181b3c68c6000d80342181b0b300620362cc0d81316606c42c018130860363ac10c06cdac21b5308678d086dac10c5c70bb0062cc018432a308600c29858f15bc153c10c04c59809ce08604c04d70430469cc10c44f02610d20c118430262cc10d04600c59821a7302600c119298230330d632610c04c0d8430360003151c0980301300300d80343ac019e33f30022b801805981300316606c0180985580312600c5980003042c01859801a73006ecd8031d6240daecc00cf1801b002b38018b30125c00314fc09803013016600642c01859801a7300616604c00c5981b00602604600c118518000c1660018b3055f003004c00c00d8030f1803456000345600616600c00d80316604c0188ac00c598031660000c0eb0061660071cc0014dc0d8287801801b0061ac02c0180b0630000c06c01a1d600cf1a0d80400c2cc20062cc00c5980310b0003600d0eb00678cd8c018b308000c52f02600c04c000600d8098058030160c6000316620062cc00c958000c3ac006c0185300678ceac00060098000c01b088e04c018c980b0030160c6000316600664c00c5980192b00311580da108c8acf180000a4e0141c0016600c03600d22b0064230064f640099e0477059a2b059887e00c8460b3256016600c4f616600c95803600c298030a600c298030a600c4f6006c27f8000c01b0068758033c68460109c00c2cc01801b0061ac02c0180b0630060b30034f600c2cc00c9580302cc00ca58030b30032560068ac06d078645678c0004f678c2202cc3c30b34f62cc028f804f70027b0004c7023782ccc982cc4370063c305994b006027b00b300644098035322002606c0981b026406d0130369ec09a7b0369ec481b0599027381321604c8581316642c04c8581316604c0d81321604c598130858b303602606c5981316606c5981b10b01b13d80d8b3026062e42c59843002601a98eb0002635302653d8098758130d4caa7b210261661d604c758131663ac04c7581316604c758131d6097e121c2181316604c1d616604c5984316610c3ac2ccc98433262cc218b30263ac21c831d62cc21800980d8098558134e6216604c7585981325616604d2980000016600d80985581312606d5981b16604c9581b296000000016602603604c0d84309606c42c40011803600c1180316600c5180304601b00614c08c0182300614c480180080024700521608c758039063ac21600c958858034a621600df990b0064ac42c0194b021600c0d843006c01843002cc0d8018b302300608c28c0048e00c06ca00d66c758019e33b3006fcc0400d3980308581b1d60599004694c0b30364ac0011800005981b14606c1194b02cc0d92b008b02303608c0d88b03605980d800c5c0085808005984303611606c89cc04c06c04c2ac000980302600c09806c04c0185300614c018531200303600c0980308600c0980308600c21800061664098eb0063ac9cc0192b12694c01a531264ac0188580325600ca580329600c958030cbdf9a7300606c21801802602cc098018b303600c0985580312600c598000603600d0eb00678cfcc0190b0100321600766c204c039b1d604d3985981321616604e398b30264ac2cc09a530000002cc04c35a83026b360d68135061ad4186b16604c9586b2960000000002cc1986b00260360261d60004c0181300604c03602600c298030a600c298900181b00604c0cc0181300610c018430000d3981321600c858134e600c2cc0992b08e64ac0187580325600ca580329600c9580322b0018026006006c018b30260060598031660001803600c598033c68e600c758001a2b0031d6003600c218001806c0186b00b00602c18c0182cc0062cc00600d80343ac019e34230069ec100329600600132160261d78858026020e42c34f01310b00098230a3009859e06c09828711604c06c0099e3463002600c9ec018430030262cc0988588098b300009a2b02678c099e3409b6b0002654604c01a7b009874e0410c59813006009821b6b4e603070009a7302600c5988130062cc04c11929804c2c70d604c13f993021813) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 10 48 0x770907a00c020047200207709003008011c8002360b71dc2400c020047200207709003070021c80071dc2400c0200400789de31dc2400c020040071dc2400c0200400785c770900300801001d370900300801000ea1cdc241e803008010007371dc241e8030080100073809003008010008d1cdc7709003008010008d1ce0b709003008010007371dc2400c02490010007381dc2400c02004000d07381dc2400c020c8010007380900300801000a71cdc2400c020050b0007371dc2400c020050b0007381dc2400c02004660007381dc2400c02000381cdc770900300801000381ce07709003070020007371dc2400c02004720007381dc244240300801001c770910900c02004001ce07709003009ba0040071dc2400c026e8010007381dc2400d0700801001c770900341c02004001ce0770900300801744001ce02400c020040021cea70907a00c020040021dc2400c020040021c8d72dc2400c020040021dc770900300801000870d207709003008320040021e02400c020040021ca77090030080142c0021dc7709003008011980021e077090030080021c3871dc2400c020040021c3881dc2400c1c0080021dc7709003008011c80021e0770900300801000e571dc2400c02004006adc770900376002004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4755 258 0 0x4d1581325604c05a04c318004c0181ac098030a600986b4e60b970009a7301316620262cc098030464a6013a161ac507813200c04c21833004c0006001300614c01853001ef30001802601600c05831804400c2cc00622b040098018009800034000980304600c29800f2d80000c004c06c0988ac098004f60f1822b02cc0980302600c4ac2edc171e1158130c9803c616600d4f60000000059803227301301b0130ab0131660262cc00981b02606c09800062640d813140e27301308612c0984b08612c2181301b02606c2184b0361664098eb0263ac9cc0992b03694c09a530364ac098b327302642c098b30264ac0d94b02642c0d92b206c1664e604c2cc098eb0210b102694c10b0364ac00230269cc10b0262cc04c598098b3002606c0981b02600000189903604c0008580981181304614608c0980d8130360a606c091600580098b300b16604c058130a602602c2980592b00b256002c1159930a602c4ff83302609160cc058130a60cc0980b0a60cc05a2b01642c0990b0169cc09825602d2991580b2561158131d602c5981325602ca580b1d602c9591580b1660747145610c1c991592b0002cc218030a600c298030a600c298030a600c00215c03a780016600325616600c858598034e616600c7581d1c2cc01a530b30064ac002cc0194b0b30064ac16600c02303608c0d83303628c0d82306604606c1181b116155e291c06c2d18003af21606c45833036dac85823118c10b2036d0c00042c1183ac00267c10b03664c08583ac0da7b010b000a168c08cb0f163e0cc82306636b0460cc08c0cda1811b430666d6a8c118aa7299ca3f54650785a30669cc598330462cc11a73036b06610c19874e10c1984306610c1183ac08c3ac01184b135c11932e12c1184b32608cc984b0464e610c1190b000011b53102304302308608cb0703608c0d8218118218118a9f28dd3981306608d3982180990b0430234e6086026008c098eb002302608c2581309608c258230130fcc018b30062cc018b30062cd8580361600d85803616152e28bc00c073f03f301cf800355c32c7c0183f300621600da1800da190062cc01a7b166fcc27bc2581b09636781b09606c2581b16606c00c59803600c9cc2185982180d82180d8430858001b0260069cc10c04c01b408c0d8230a3001b06ae10c0d88584301b00302606c2581309606c258003600c04c5981b0121682376610b0023216fcc00c1180316600c51803046216006d0c22c08c0182300622c2a3c5138018000e6e0216039700069ec009e7042c0230362cc00042c0d821801b7e601b04606c2181b08606c1180406d3d80d810c0d80132160860369cc10c06c0981b09604c2581b09600d8137e600360260671cc0d8018230050f80d813003009806c85840d80316606c118518006d08606c42c2580d80181322b02678c94c001b00604c4c780d90b01b45603642c06ed19419873616606c08c0da10c5988581b16610c06da98231664518b301195be56380d850b8b350645981b4f62cc4581b026066004c8581309610c2585be04c2181993be04c9bf115da302678c94cf180b302612c858b30368b30962cc0981b0d63261ac04c02300608c80314600c11801a193d80180e5e000e3c0821600c41b042c801a7b00000021606ca5810b027b10b03600c6c650c01dab0069b1803286006864f621a18030d8c343200621601c9c09ec070e000c598018b302581b09606c2581b096006c027b0364e608603608603610c00d90b003604581181b04606c458006c09801a73043009808606c00c0980581301606c2580b02600604c13d80d809819bab0006c08c01b21601b68606c0188b03608c28c003604c00c02601b08612c0d80181300b02602c18c001b12b01b21603664c06c8580d809dbb406d40108d100d8b30362cc004078071f042301bf8b3036d0c06da181b56ec0d908c0d93d81b48462cc0d85981b273c9b745606d15d431b1c0d821192b0362cc267896f0362cc0dc23203c9192b240d92b01b6118036d0c036d0c0d93d81b4f606d3d81b4f606c4f600d80301b4f638b80d93d8b301b21601b68606c01a04606c11851801b42181b10b0960360061ac02c0d80b06300364ac06c27b01b2560361ec0d92b01b216203642c06ed9a036a0078600004f68881b16606d16606c5981b1669ee11804038070f0009ec06ee0b30364e3935e64c0d9939c635f81b03c329606c04f606c5984c712ce06c5981b4f6403913036b9300203621601b408c0d8230a300dc2301b02600601300d84309606c00c098058130160c6000d80316603642c406c5980d804c2160263ac09842c09a7302621604c036b04604d2981325608d298232564404d68c44c78131664098b302636b01302301302302652c0992b04652c1192b02608c35aa304604d0d6aa302600dac098b336b0462cc01b58330265460cc3590b00462cc08c0db6b00011825811a06c1181b09608c12c08c0da8130660118e0e04c42c12c08d3981308602610b01190b02606c75801181304612c0984b04612c118004c06c0988ac098b302610b000f181b0269cc16604d3d90b045616604c75803c602cc01b02622b0261e303600b3026c4c5992b0369ec5994b000000005984b01b04b01b10b01b14606df980d885803608c0d84b03612c0d8230080da7b01b02581b00980d86de04c42c12c06d3981308603604c0d84b02612c0d84b10b01b0b301b7e6003604b406d09601f9a7300642c0d82cc0da00c8eb006a4ac7e694c0192b7e600c21603600c598031661f980316621600d8030a600c298030a600c2980329600c9580329600c958900301ffc037f81f98b30069cc018b3065e800d9df9800603612c7e601b16600d823206c5181b04600c42c0d8031460001b00dee42c12c0d5c0d843035f03602581b09606c2581b09606c59806c10b003600c7ff09603609606c01885801b11606c04f608b02303608c0d88b001b004b1bbc06c002580581b01606c2580d801885806c8580d94b02581b026156004c8c602615604c463119e44b910eb6c09800557002fe0858131d60011fc0859930085a7321604c463042c809b23000042c0986d62ac09829cc255848f8134e6202636b0130ab0136462730930f6a8c3d813231c3d90fea8c0980cc0982731660054f002ee6d60cc2190b0260eb2160260eb0269ec009cc41781307b32604cc987b026dad39843026156004c0181300602615600c49803616117e21dc00c002a38016f3f3003213c273024c098b321604c0190b0062cc07b006fcc42730061f989300621600d918139803059a730030598034f64e604c01812168130076604c9cc00980302600c09885801b23013006b0c01ac3006b0c22dc4378018000053f002ce000697042c098b30260062cc010b01347300130060867026b4c02600c09815f8e6002678c94c00980305301b0132160134e600989347300987b27b02610c12c09a2b01321604c0190b0134e60809873600269cc04c42c009b531262e6c08ff0272ac10be04d4190261ed3d8134f6009833081308642c02ae2cc004cf192981301660269cc04c858098b30130d632604c5981320d93b00756c01a83600c9d801918000537027b0002160061ec0194b00821600c41b042c801a7308584f602161ec09855801300604c018130032327b00342730061b184e6400c42c0014bc027b00304e62cc018026049801321600009ed398430133ab004c0180261ec02642c0269cc01312675600983d802600c04c1ec81308642c0984b000980b06301300301ec0190b01332602642c04c9580981b110260108c8800980407800052742302cc42381345604d15868f026108c9192b0262cc23b881f0262cc09c23203c918136460f6c8c04d30c09908c3d89ed2118b30f681325643d92b21ed08c00c09b2303db2302600c0987b4f604d3d87b4f61ec27b0f604c0180d80301b029e1ed08c3d8b30f60061ac02c3580b0630162cc00c3d92b07b09ec1ec9580302603604c8581ed3981300604c2ac098934230f69ec3d809a10c3d88584b0f610d3983d90b0f600c8583d92b02600c88130078604c00009ed1108131e18134f708c100e0000051f27b02cc41f81332604cc986870260f0c8994b026027b0262cc23788170262cc09a7b201c898099c9800c0130f69cc04c42c002624ce4c02708c3d802600c04c1ec81308642c0984b000980b063002600c14c018b30134e602642c04c5980981b0260042c04c2ac09a10b001323181308580d604d6d86b5b61ac09a1ad5b604c000028b8014700858131d604c4e642c0992b10b02694c42c098b310b204c5981325621604ca580000858131158132160003c604c21604c45604c1e3016604c42c0000009f81669ec042c1158598131d600f180b3026c4c9582cc09a7b296018b800216204c076604c00858031d6110b00694c42c0192b010b002600c098030264e600d8098030a600c298030a600ca5821600c9589003000000010b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 10 48 0x1dc2400c02004000d03881dc2400c020c8010003881dc2400c02001700e1d3c1dc2400c020003871dc2400c02000300e1c7709003008000283871dc2400cb800801001c8b1dc2400c020040071dc2400c2800801001c77090030080122987709003008010008a71dc2400c1c008003a9c770907a00c1c0080071dc2400c1c00800239c7709003071290080071dc03070020011a61dc03070900080061dc2400c1c24002001c770901c008000b587709003070020008d71dc2400c1c00800445cb71dc2400c1c0080071dc2400c1c00924001c7709003070000d187709003070020003471dc2400c1c0c80061dc2400c1c00832001c770900307002004003aa0770907a00c1c0080100207709003008010008e71dc2400d2900801001c7700c900080100187709003240020040071dc24008010002d61dc2400c1c008010008d81dc2400c1c008010011182dc7709003070020040081dc2400c1c009240040081dc2400c1c004000d1c770900307002004000d207709003070320040071dc2400c1c008320040081dc2400c1c0080029dc77090030700242c0071dc2400c1c00866001c7709003070000e187709003070020003871dc2400c0200472000ea8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4943 384 0 0x5800d8098030a600c298030a60c3f0003006c1ac0180b06300192b0034f600c8ac00c958003006c98b8130064561ac00cf19298033260953801a39800ca580184560064ac00d1586b1e300601600c3d80d86b00325602c3590c61ac01604c35a75e04c8ac0d6c6c098030f186b0c371661ac2cc098532561ac01a7b0d614c002cc358130d699b81322b035b1b02600c3c61ac19306b128f1661ac2cc198359101301b0131930002606c0981b0260027b25604c06c0989590268ac09a2b27b0264ac68b0364ac098b308013d80990b03642c0d8098c98256296313027b62606c4ac0da2b27b0368ac0da0f680da1ef3984f606c9583d80da918c992b427b0362cc006cc981b59cc0d92b0000004f6c4c0da73031319304ac52c62613d81b028580160004c058130a602c0001093d81312b00d0b4f602c9580b1664f604e858013d8131898058eb0163ac0058a58c4c27b01645602c00980d8131158001300604c0181300606c0181322b00604c1e30420115803c60002cc01806c0188ac12b0062cc62602f1c59b130064139813206c04c2ac2564098eb0263ac9cc0992b03694c09a5309cc4004c0d81303604ca581316604d3d82732564e60006269cc9593981898c2f03602603602610c2581309610c2584316604d0362cc9cc04c06c0981b08612c0d88581b1d604216208d29821606c9590858011a7b042c0d8b3210b00d823206c5181b04642c062642c958858000313184e0360000008581b08b03608050b00b4e602c8581321602d3981312b016d4c95d0b01694c05a94d0164ac009a028580b29604c5980b4f602c5980980b3260168ac95915800c4c9580b456031301664b983e32602c52f8330260a160cc058b302680b1661d5c15dc1981301664c199552495554a4ac000c4c95982e9ecaaaa52564f601f819ec4c95a7b8469ec9594218108c9580316600c2180316600c5980316600c5980018993d801852b8223c2075f108c9ec0192b02138033c13da11a7b16600c958034e600c8584321600d398434018eb0863ac018eae10c958034a610d2980325610c13d80316600c62600ca58030b30060958039a619323de02603602632604cc980d99303604c11571137134d107105701309a604c0d81303604cca7a1606c09948e0364438130134c2db02603604c11ef026994b206ca581329606d1470262cc7c390262cc91316604c599131afc0988f7802000054d329604c46bc64c09a6988a78519344fc09912f134d0ff104f01301eef34cf271efe04c5990262cc09934c09993f42cc8f147e51baa321fc04c64c098b3026a2cd518d0e04c4d300adea8c0999301b71980da758c994b022fe0013d94b43dc411c3f7c0d9930367b79e3ec6606ca58c870000013d85064d14703652c31994b0369ed17f0362cc0db1319ce06c5981b4804f606c00980d8098c9813117f00013d852c8130c9913f02652c60b03652c09a7b40da1de207e1fae0f6702606c0981b0269ecc7f036c4c098b3197e04c598130000004f602603604c9a652c013d94b439c81ba2b26994b4f742c00027b4560134ca5a7b009a613d9932fd94b004f652c99357ecc9934cc9a1be853a05e80797eca58c774f6a3267af9e2e000013d884134c0c994b064c0994b4d30001193204c52c4d30c994b064c0133f3c7d380f5f1e2e26981318de64d8999362604c26999316604c00000004f604c9934013d90d7427d027401cfc73e7c64cf573c3c633800027b24a599329682be613d9101301b01322b02640d80340980351580340993719e3425c59813407c018b31f2e0f0702637180302662fef300328bc0d80321dc0980345600c09a018033c60018059902664c019930267bf80329618aca58ce700652c0194b006c4c01e13407ca80316600d3d8b340188de002603604c45604c03604c45606d02641e34045600315c0000016604f0988ac2cc099930078c28102cc09a7b00598139a69930267c3803326544409e1302652d84c0194b01301b01322b02652c01b1300652c65f881b006813006a2b00681326533c680fe2b200c3ffcff71663e3c1dfe04c0181300604cc4fcb600c5984c70062cc801944e06c0190de04c01a2b00604cf4c019e300ace0061db800980d81311581300d81311581b4099078c144560078c311c5981bc5622b0b302664c01e30a000000005981300134c993411134c50fad3219c04d30b4ca2b477b8269a2b1936266cba2b5a68ad002603604c45604c06c018130449a678d0801dee8ac598269830fd1580181b00604c134c019e3000d15855f006b4c091581340185989a622b29645600ca580329600d89822b0060b3086e00c1009a664cf193268224d33c691663bdd34c4f18b3685a285c5990be09a62ccf185060b322b081303c6115813264c09845681320f1a10a2b16604c32601e3061b88422b16604de1813c60b302742d0000000002cc098c980d99301b10b01b01390608c06ce570260367238a301b90608c0360d603664c03664c06c04c0d88b02622c0d88b0329c06c0980b6c0d84581b0c981b269901b21600c0994b01b2160036c4c06ca581b02652c06d89803026b6c00c0d9930360c980d80b34ca5864c11864c04e418393c64ca581300682332652c118034e604cc982338fd298c9c8304638dcdd719335fc359aae00c598031660d60d0f0c98130c981329604c29b13432614d89813006269804cc9f323c3581315180354600c0151800046717842c03608c6a781b14606c1190b296042c00321c9ec06c0000010b208c7581b1d621606c9588581b4a621606c5988581b62606c5981b25642c27b296088584f608581b002603602615614b204c758131d64e604c9581b4a604d2984e61b9e002606c0981b0264ac098b3026c4c027329606c04c0d88b02622c0d88b0362730018fe000009ec0d8b327301301b02606c2184b036929649326389ce07371cdb7294b6363266a384f6052e6980c770000009ec4209a6064ca58c981321604c858134e6032694c3264ac0099b1e0351c4d30264ac1930262cc19302652d34c0003260031bc00000009ec19813024e1f37fcdbf36bcd8719334fc00633800004f652d2994b04a652d2994b4a6f0c4f614b4a652d299206c00d39813003b062ac00d026006ee30037e624c06c00334df71800d8098030a600c298030a6062f80000301b0068c9803296c5600d8980194b0032160064ac00362600652c00ca5801b13100327b006006c0991582301b40980da28c0d8f1823001b166006c04c0d88b02622c0d88b0315c06c00b303611606c019158c983c6401b62600c2cc0d81329606c116606c9ec01803664c019931206dc2600629600642c00c85801b1300190b0360068130039f608c00d0260068a300376608c06d381b0d2f003296006c4c00ca5801b13003602600c298030a600c298189e0000003006c099158ab01b40981b278c0d8f18930806c2cc006cc981b16606c5981b2968006c0988ac09878c0c4701b05980db1303600ca580d80005981b09a603660c000000d0719303666b8030002698000000b4c01b00664cd2722b0068ac01c833268ac00c7580325600c95a2b064c01b13256800601b00604c456006813003529801c833c6006cc98019a4e1ac00d15803456006c04c0185300614c018530061930c3f00345600000c01b0062cc0194b0068ac01a2b0032960063ac00c9580308ac00ca580194b003626000608269801930d720c000c9a4358d274d313c61acc9d0b067f8333c00cb7193134c32678c3581661ad89a1930d62cc0000001418c9a78c4c981322b08c993c664c3c664d22cd0d600c64c1e31660d680d8b300329613c62cca5d0b3262cc19ee64c09822b32bc09803078c061b8b30d60598130a6c4c598032962cc29800002ccc980dbacc06d58c64c95a7301b0069cc0027b25600da00cc980356b300612b0004f600c958000652c589864cc4c0194b188c9594b0069ed898031666264018b3006a7b626013d803002603602632604c0190b00013d92b04204c0181300612b006296409864cc4c0194b180c4594b0069ed898031666264018b300600000009ec004c06c09864c0980d80302600e418003264ac0130264d02600c098030958c99898c9989803052cc4c32652c32600c598c4c32600c5992b00600000027b132699ad46c64c95800000004f60862604ad3d8c4c27b25664c06dcd6036a363264ac424f600e85a2b054f664c959cd627b00708c95a7b2569240da00c32600d16619ac0192b16600000027b006842c4c32662600ca58c364aca580353db13009ec01813016000365df8098858004c11851804e85806c098b87066004c058318003600c5980990b1013166026801813) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 10 48 0x770900300801000302360770900300801000304460b71dc2400c02004000c20770900300924004000c207709003009fe0040077f4770900300801001c77091530080100187709003008019540071dc2400c3500801001c770900300801198002360770900300801198004460b71dc2400c020046600207709003009240046600207700c020c8011980071dc2400c020040083de541dc2400c020040071dc2400c020040094dc770900382c020040071dc2400c02004006edc7709003008010000a3aa0770907a00c020040002a07709003008010000a2360b71dc2400c020040002a07709003004000283471dc2400c3200400029c7709003009fc0040077ec770900300801001c770900300a520040071dc2400c02000383a9c770907a00c020003871dc2400c020008d0e1c7709003008000e11172dc7709003008000e1c7709003009240003871dc2400c02000340e1c7709003008320003871dc2400cb8008000e1c8b1dc2400c020003871dc2400c28008000e1c77090030088a0e187709003008002283871dc2400c024f43861dc2400c02004000e0ea81dc241e803008010003881dc2400c02004002343881dc2400c02004000e11182dc7709003008010003881dc2400c0249001000388
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4594 639 0 0x4c01804cc2c00980182fdf60c00a604c218018004c059298029961604c9ec1980994b0134e6202652c002606c0004cf18230265f9c5180130bcc2cc002602c94c026c4c0581314b0a62bcc0993d8330132960262cc404c59802664c100260a60026029809803002614c1981311640980b21602642c0180b2960026006ecc118132fbe28c02600616180180004c05929802606c009b1302602ca58130a6026acc198004c17d7946004c2cc0980b296204c058b301315604c218258134931398098458016004c092614b026c4c058eb0163ac0592b0164ac05a5301694c0592b0162cc9cc81316602c000274e000000009ec218b327300b08612c058858131d621602c7580aa604d29821602c9580980d800b410b0162cc000980b02606c058000004e7c9ec0d80b00021602601604c0585180b02603604c0584580b120d2994b4a652c1544832964a652c0009cb8000004f6009878c058022b02cc0980b02614c058027b001602cca58530169cc2cc0590b08ac2cc058eb0078c0598136264ac5984f652c0000000059800980d800b4e600c8581321600d3981325600c5980b1d600d8980b25600d2980b4a600c9580130a1604c0181300614b006c02c45602c01814b28592b0068ac7580316600ca5803a1600000004f6000600013006001300658300000c204c018c980b0030160c6000625600664c00cc980192b100327b0060001303600098230a3001b0265d9c598004c05831804c9580302632606c098958098b30133260262cc50264f600c0133260801300300130003004c00664c00c8580190b003256001300608c28c00000300002602c0981b001303601325604c0199301b0009928c0130b301325604c0199301316601b02600c0d80301308612c04c06c00980302600c009c8313d604c64c09800196e6578042f2e18d803120c05ddc0c6c01a7b351cc981311580181b00604d20c01933000c0cc018130000c0c980980d8098558013193102606c0981b0260001898c981b01301b01308612c0984b08612c2181301b02606c2184b12b0c98131d604c7581329604c958c98134a606c958131663264098b30264ac0d94b02642c0d8eb206c5981316632604c42c00064c09a53042c0d92b0008c09a0858131660004c0d81303604c0000031319303604c021602603602604604c1185182302603604c0d84581b002603604c326004cc9816604c0181300604c0032600c2cc95816600606c0181319300604c1e30000d398598132160c98598131d600f180b300720c9582cc01a7b296000b3001301b026064c0190b02642c01a73032604c758034f632604c958034a632600c958013019340980302600c25600003263ac01a7b32603130c980325600606c0181304d30064ac598c980316640018064c198eac21864c19900610c64c018333ab0064ac000c4c13d8235c218193027b01e780325600325600d3980321610c85832600c7583316600ca583325632610d2980325610c598c990062cc0192b00652c018b30060958030004c00365c9c04c42c002606c0981b009cd300d813036004cad6000d96d80181316602642c404c5980004cc981329604ca5a04eb58172f001319302600c29809854604c01aa300604d3985c3c00269cc09803166204c018b30130464a60139a664c098430330001300030002600c09803026007b8c00180098030f180400c2cc0185e7802664c1002600604c006166009800000c5f38000980302600c09801e530006002603604c32604c00000b4c019e3000c0130063ac098eb01300604c018139a664c00022b0064ac0064ac04563261026078c193002664c03c604c000c986b0b325600000000598131d60016604e41859809cd332602cc09913980980d8098558130062cc09803166004c018130060b3204c758031d64e600c9588b4a600d2988b25600c5993980321600c5980300009c78000000027b0062cc9cc0018598131d604216204d29821600c958004604d39821600c598018b302600c59801300604c018130000009c393d80180010b02600c1180302600c518030460001801301b026193002600c598130062cc0980302600c0999302642c0190b0269cc064d29864c95845600c7580316600032600c8ac000000004f6000e8588acb7780980d80991596b71647001303604c0d809955e0364678130142c0980d813577c569c0d813028581b9a665381b549d4a728ce48c0d82dde050b25604c599617204c5992462cc098b3246363813256557c81b25604c5bbc0100002a8592b2d5e2c7e026a162c0e583c098b3204c598132858553953f0ac8c701322b0262cc09a8b385634781300b1f0ac09abae2b3e1ec09aade50b0d6553c0992b21ac9581328586b9a664f991ea8fa93e517dc586b2202603602645604d67f16604d6370062cc00980302600c098032a5c0d80322fc0980345600c09a218033c6016640988ac09ac1e00c95869325600f3dac6e54018b300708c59a00c4772b8e2b2e06c04c8ac019bcc01ee3317ca8b8a2b801a7b0064ac9db803256002603604c45604d0000016604c1e302603604c03604c45604c3c606c62b950f02cc0de7b0115803c60205981384603fbd02cc09d0b515813585c01a2b2a2204f3d813256cf600c9580980d80991581358df4990062c4e2cc00980302600c2cc267803166400ca8f03600c8b702600d1580302686600cf1827ae00c958034f600c9595bf158f03602645600ccb600f29989e541c513c00c00980d8131158130459801303604c0d813d26022b0078c00000005981300d8131158130f181b188e423c94ff02cc0d801301b0260011580316604c0181300604c0181b00604c142c019e30122b0268030b3142c4564ac11580305980310fc01b006a9b80a1600e69a2b30fca7b8a23801a7b08ac0192b22b081303c6000008422b16604e11813c600000001660261ad5870264560d6c6c09878c35cd3186e2ce69929de05986b2204c69b03629d84ac81345604d15954f0264ac69b0364ac8800981b02606c09a7b0262cc9eb8131660260360274ee2581322592b16604d0362cc0d914e02603604c2aee0015770c2f018984ac0da2b0f6aaf81b45606d07b406d0f7a0c3d92b6830364ac34181b14ac95a76e06c5981b4f606c599100dd2b036b4181b2562cc3d94ee06c5990123a561dfd0ec9192b2460361e3aaee2000184e062648c0d820142c0592481312b00d0b40592b002680a1602d3d81328580b16604c543c5b026050b0162cc09a02c5980b1dbc0985878b604c62602d1592b22b0164ac005a2b0c97307c062602cd4b4d46055552d35195554b4d46846a1df800182e62708cc4cd4b408464ac018b30062cc018b30062cc029fc115e84600ea581ddc000afe8460efc8a775114ea00d15d4b45600c76f421180312b13d80384600c598030031304ac0193d803108c59b130064ac0185980334cd021192b48b354cc5980008462cc9581660313025627b84662606c05827de13c701b026050b0653803644b818f2464dfc06c42c06c04c08c098230a3025fe91381b10b06603602c1ac0d80b06300364ac06d3d81b0269ec06c9580302680181b25603642c406c8580302602c06c016036a1618c9586b01686b0c60f69ffd0b0d600c5980327ce13bf0f601ac09a7b02614c9586b0069ec3585325604c01942c35813193e647853387b200c3581878561ad398130d64d3c118997835a418358134e60d64ac41ac9581300608c94c119930d60269778430d66d60cc358430361ec003602600c298030a600c298317c000301b0061ac02c0180b06300192b0034f60069ec00c95880193d800d3984cfc0d8030130ab00624dbcc09638019f9800ca580190b0034f60064ac000d8131158130f18315c06c0b3006c04c08c098230a300d895f8b30360b301b0030d601606c05831806c958030b303604d3d81b045981b27b0061b3e00dd0b00602c40186b036863003016006c01a7b0032560069ec00c95801b01300614c0185300614c189e00000d3d80190b0032160064ac00d36702600c42c0d80301302300608c28c095b801885803000360161ac0586303602c00d8131158130f18311c06c2cc06c9581b0069ec06c002cc01b0130ab0261e306fb80d809a55e10c0d85984b01b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := rdLv WT 10 48 0x77090030080046187709003008320011871dc2400c020c8010011881dc2400d560080061dc2400d5600832001c7709003558020c80100207709003008010010570900300801001703a9c770900300801001703aa0241e803008010017071dc2400c02004005c11182dc7709003008010017081dc2400c02004005c03481dc2400c020c8010017081dc2400c02005ff001c7709003008019640071dc2400d6900801001c770907a00c020040029e07709003008010008d29e07709003009240040029e07709003008010003429e07709003008320040029e07709003008005c0a771dc244580300801001c770900300a580040071dc2400cb000801001c7709003008012e58770900300801000b971dc2456c0300801001d3c0900300801000ea74f0241e80300801001d3c1dc241e803008010020770900300801000dd71dc2400c0295c01001d3c1dc2400c020040023613c1dc2400c024900100213c1dc2400c02004000d213c1dc2400c020c801002077090030080142c003aa077090030080142c004460b71dc2400c020050b002077090030080142c000d207709003008320050b00213c1dc2400c0242c0071dc2400c0200400721c7709003008010025671dc2400cf300801001c770900300801001547
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4367 775 0 0x28591592b484560f185778b3243c142c5992b02cc0006264ad3d80c4c5992b4561026078c00001084562cd42c09e300000000b30130d681322b06b63604c3c61ac1661ae698d5f16604d3d9bcf20b30661ad1586b1e300601600c3d80d86b00325602c3590c61ac01604c35b21e04c8ac0d6c6c098030f186b0357c5986b0b31bcf06b001660cc358130d681322b035b1b02600c3c61ac5981306b3262cc358132960d622cc3585983306b009a632652c013d993052d24563260f18b3626000009ec1664561026078c22b0130d664c09915835a04cf186b3261ac0598130c9802cc35934cc98421158b34d30278c16604d89b79e00000000598133260d664c0986b32604c8ac1a8e0d678c3599301ac2986b064c358b302684586b05329613c60d64ac1acc986b0261acc981322b0bcf8359e30d664c3582cc098359931661ac2cc41ac000598330d610c198eb06601cd8eb066000599b5f50610c1987583339b50678c01660907086166c0000b306642c2cc19a730b30663ac2cc19c730b306694c2cc1992b000b306652c2cc1992b059833026156004c0d81303604c009f78016d90b31604c06c0981b08b03604c758131d6006e5c0b6c193139855813156004c95806c9581315604c5581332724c0134e601301b002610b01b004c06c002606c0981b026001b02606c0260930262ac001b02610c12c09c930133269cd5ec3262ac0984e624c098c98ddb80132bd8130358132730009f3864c04c2184b026012c2184b08604c2184b026003260264ac098eb02720d39800dc7815183260098006c0004c0d81303604c003604c0d8004c49b69804d8981b02629606c04d08604c9ec258c77802664c10026036004d39804c10b01b013006004c06c0981b320e000981b02606c098006c00c001300600999301b001303604c0d813000d8018004caf6003604c21825813296370e04c01a2b0132960804cc980009835ec00986b0130360130c981362604c0d94b02614c04c2184b0dcf809915804cf1929802616602652c404c598098a0c0cc64c0269cc04c06c04c2ac0098c9881303604c0d81300009ef819302642c098eb0264ac098a58132562ad298c98ab2561b871930262cc098000000009ec004c06c0988ac09a7302cc00981b02606c09806c04c0d85302614c0d85303602cca581b0269cc2cc0990b08ac2cc098eb0078c0598136264ac5984f652c00000001662202603602632604c9580316604c858034e604d0063ac098eb204c958034a604d2980325604d398098034e6004c0181300604c1b4f27b03602600c29803029600d89a7ae004f5c0000013d800030001192b102307b0230d600c118030d604c006b343c1187b00608c0186b326008c09993002302608db1702634de10c119b58330230361ec0d800c098000c0d8030d601600c0583180069cc0064ac400c42c01806c018130ab00624dbec0349e0067e600c657c000d80586b01618c0d80b000364ac0d8034f600d87b00606c0187b01b02615604c49af58197701b1a4708606c2cc2580d80b00181301a0e001806c1ac0180b0630000301b01ac019e32530068ac359e068fc00d1cc35ee00642c00d1580190b003aa61ad54c018058030f60361ac00c9580b0d643186b0058130067f99ee0d64ac358034f60d62b7c8ff200c35993366e0d64560d604cf192986b16604c6afdab70d61660d642c41ac598344ecef86b0b30660d6000230002606c0981b01301b01302302608c2184b04604c06c0980027320260000352e021612c0db19e9cc8581b01610b0131d602c21602d3981310b00aa601694c05b53aa64ac05aa530164ac009aa989af70262cc80b16604caa602c000000c4c0599de64c04cad702323dc04c02c098b302680b16602c797026aa60cc0585bf06604c0599306602c00980d81311581300610b115801e300604d39803085845616604c75803c602cc01b00622b04ac0185992b0b303131664ac01a7b16652c0000002cc0032280d924ad3980308580316606d006475803525600ca5300625600c21603692950064ac200018992b0069ecce7018992b19ce00c95803159e11de42c87a7200c958b30b5e00c599000068a216492b442d55292b00031325666fa7b2560492164ac92169ec8592b085843020d92b10b00610c803506c0192b00031327b0030085840f3e20d88580325605b701fb84f621600c95800858031d6079710b00694c42c0192b02d788580316621600ca580316600c95842c018130858098eb02610b0269cc098858279864c118134a60c9823256004c194f32ae0c981316604c9e604c00000279e0000004f60cc098c98330d642c75810b00046cdf842c03608c0d86b03628c0d8230004f1c64c06c000042c0d84581b9062160193216011801b2560021606c032754c118858004f32046cdb8064c08d94706b0230d64f30460000277e0000005461930d60023216011d53000004652c408c1ec08c1ec08c3d82364fc0d8230361ec326000f664c1981183d81183d81183da03683d80d87b464ca580308580d80332664dc8032960c6b8004edc00027b00652c000316606c21606d398035064d95700629694c01a53495803013d8a58036264edc9009ec01801301b02622b013085800981b02606c09a7302610b08ac2cc098eb0078c059803602606c298130a606c2981b016652c16604d898b313d8b329600000016604c0d82980f603604c0d83d80d87b000006c0181b00610c0d87b401b408c0d8230a3006ca5806d3981b02690b03610b00f603604c0d83d80d83d800d8858801b04606c3d81b0f606c1180006d8980d94b00d84b01b07b01b0f60068ac06c0d694c06cf180302600c098230000d80b4d1580d90b03600c858800d99303608c28c006cb4c42c0d835a2b0432650d694c64cf1cf3232604c0d8480c98b30f604c3d80d87b01b2799146808c0261ac098275e1930a6c4d0c9853050642d4190b50604c058003602664c004c11813116000d80988b066004c058318003600cc980984300300036000982302622c001b01308b000980b06300992b00604c9ec0d8809a10c0993d803004e4982004c00c004c00c10b003004c0188004c0182300622c0000030004c19ae006004c019e32530068ac310e00006002600c0583180018958c57801a2b003256000c026926000980192b01604c863000986b0060ccf0261ac0992b02600d3d83580268ac026c6c098033c64a604c59861fc04c2cc04c9588098b30358ac702600c21803026613c1981310b0000008c09a10b0360004c0d81303604d21600027330ee04c12c06c2181301b01302302608c2184b04604c06c0982730130169cc04c22c00b00260493016000062602ccc711602655f88b066473813049306602c2d383302602c458330169cc0590b0263ac0594b02609580b4a602d2980b25602c5998af02680b16604c9580b29602c7580b2164058b30262cc058f0e002603604c45604d398115816604c0181300604c03602600c4580311600c458030b325600000166000d398598132161158598131d600f18598130c4c9582cc01a7b296000b3001301b01325681329600c5981321600d39813401c831d68131d6540992b00694c09a530064ac09a730130069cc840980302600c098080031321600d3d997e031325632fc0192b0032adc0d803237c09900604c8032562cc2cb8031664167c0f9c00184308b086036325600c45803086401a6c600c9580018993d801a730430069cc03c7813d80f7c0192b00192b0069cc0190b0862cc0194b0868031d610c758031e1c2192b00694c21a530064ac218b30b2e4018b30064ac0194b0062cc018256) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := rdLv WT 10 48 0xb71dc2423003008010020b70900300801000ea72dc241e80300801001cb71dc241e803008010020b71dc2400c010008d72dc7709003008010008d82dc2400c0200400445cb71dc2400c02004008d60b71dc2400c02006340020770900300801001b071dc2400c0249001000ea82dc770900349001001cb709003009240040072dc770900300924004008090030092400400235c770900300801001ae71dc2400d2400400445c7709003008005d987709003009240017671dc2400c02490010017681dc2400d750080061dc2400d7500924001c77090035d402490010020770900300801001d671dc2400c02004002343482dc7709003008010003481dc2400e5d00801001c770900300801001ee71dc2400c02004000d1ee8970770900300801001c7709003008010011f71dc2400c02004000d11f81dc2400c02004000d04d81dc2400c02004000d08f81dc2400c02004006b1c770900300801000347060771e803008320040071dc2400c020c8010008d82dc7709003008320040081dc2400c0200400249c7709003008320040024a07709003008010025b72fc770900300801001cbf1dc2400c020c8010020770900300a5a0040071dc0300832004000d1c770907c008010018770907c00832004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4281 910 0 0x4e7d809802161e7f0131d60131660269f6000230137662046000009811809811809811804c0002163ac0858004604c85d83002606c0981b02664c21606c04c08c0982303622c591c82b81b026042c04c08c098230a304604c06c0981b08b03720c42c04c7581316604e7d90b008c098b3000042c09c839f63ac04c75902645604c42c0027d90462730269f639fe0262cc04c5981327d81332604c1199304602604602604604c9f608cb1fa7fe8279bae02626b811bc5e0260460268118d2e04d3ec858230b8e42c0981d7216007809c830745c02642c02645600001181376620461398000260460260460260460130000008589cc00023026001b01302300608c018530060042c0980304600c0980308600c1180069ec858000139842c00c59809d830400980181321604c01a73001300604c0181302c6e203e00000c59801300608c28c0801800858004604c858b3002600c0980302600301302300608c018530060598000c1180302600c518030460001a7b21622b000010059804cc982004c00c004c0182160060130000c958000980302600c0980003082004c00c004c00c10b0030130032960004c0182300614c001800085881301d98001300604c0181308580980358600d618035862c5e405c00c000092e0073c000858031d607c710b00694c42c0192b0262cc01a7310b0062cc42c0194b10b0064ac21600c0013b06002606c0981b02601df71dbf006c04c06c0260930262ac009d83003600042c00002302690b09cc00981b02606c09806c09a7308581b01302302608c0d88b03613981b01301b01301b01302302608c2184b04604c06c0981b08612c0da2b08098018131158134e600288ac0016604c00602600c298030a600c2980303ffc6d380000000b302600188ac1000980d80980d84e604c2cc004c0d8130364001303604c0d813000b1387fb83bbe3b4e03602603604c0181b00602603604c0181b006000456000b301300614c0185300614c0180000000b3026001804c0930062cd398034f6013982cc00d15804d3980980d813008ac0262cc04c5981303604c0d81300d813025181b08ac0d80980d81304a306678c0980d813037e0cc0da2b02642c098eb0269cc098598132562ad299158ab2561158131d604c5981325606ca581329606c959158330598331ebc0980008c0990b166004c0d81303604c03602604604c1181b11606c0b303604c00000858b30008c09a7b0000515939925691592b4e6422b078c2c9c59a731668ac3df91664ac0b30003132569ec0c4c5992b002603602615604c1398b3002606c0981b0269cc045600f180000000b302601b0130ab0261e303605981b0269ececf905984b0006c02c3580b0c606c05801b0130ab0261e303602cc767c06c5981300303600c3d81b08612c01b0130ab0261e3006c0994b01b108606c2cc2580d93264e64a5a32652c9eca5a73064c14b4e648ac64c1e3166c4c000013d8166004c06c04c2ac09806c04c3d81b02606c3d81b0f609cc0002cc0d8134e622b0b302664c01e30b3026c4dd9f000000002cc09806c04c3d81b02606c3d81b0f60001b0f606c3d81b0f606c3d92b000d8098558130f181b0059880d8b301b0960360f60361ec0d84309608603610c1ad9159e30000b3006d5991581b3c606d5981b005984301b4e601edc0000b303642c2cc0da730b30963ac0f5e16612d2985984b2560016606ca585981b2560b3086001301f2e0030eb381300645604c00cf192980400d1cc0068ac09801a2b004c018930068ac000063ac00c8580322b0034e600c22b0761c0098018002600181300f8f0000d1580190b0031d60069cc0191581300621600980304614600003045602603602615604d3988ac098eb0263ac098b30264ac8ac09a530000008ac098b3006c098128c0d94b0264ac0d94b011581b01301b01308612c0984b08612c218b302681b16645602603604c0d84309606c000460004c0181300604c03602604600c118030a62c2e3e1c00c0000010b026e63cfb21604c958858034a621600ec190b0064ac42c0194b0010b01301f7e001a2b02600c85802600c118518000184098033c64a600ec180001a7300310b00022b02694c10b0364ac04c06c0980022b085800981b02606c0994b042c0d92b006c04c08c0982303622c0d845606c098042c04c06c04c08c098230a304604c06c0981b08b036004c06c04c2ac009ac18e5381300604c0181300d8098030a600c298030a62c1e3dfc00c58f89cc0981980302600c218030860001915813b069cc09b532569cc49a53006a534e624c958039f69cc0192b00652c0194b0a9cc018b30069ec5989cc04c07db80068ac09801a2b1ca702600c4980345600006102600e419e3006529801cfb0100347300190b0004c00cc9801801300652c01a2b00622b00329600060363c0980390678c0194a600742c0003256000986cb801804c01b1b02600c05831800c95800d1580030262e04c019e325300664c100347300194b00311583323984300008ac218035a600c45600d698035a600c22b003162e8e608608ac1980308600c21915801af4730034e600c858432161158031d60cc1660cc959158434a6011580316600c9580329600ca580325600e39a2b00604c07d7801804c0188ac01a2b0001a2b001a2b00600980316604c019e32530063ac0003166006001520ce878e7f8e539281307cce7381321604c85b96e394e04c859cc75cbf0130727ce4389066edc0986b651d93f0136360d6c6c09920c35ae5e04d6071eee7939afe6ab8e2f9c070d6161e583833247c0980cc09a418333e61760cc09801a70661ac404c78c00098b30098b30130037e61c973c600980307838d3738de04c01b82e04c2985981300610c01822b0e538130061e3009cfb0130d632604d16604c2cc1980988ac1cbf0404c078c000980304604ec1804c59804c59809801bb304604ce478a300261acc98130060eff1a5e719c09803703c098530016600c098002c18ab0131660262cc013078c0981ec098160c3d81357fc3d9dde68f81315fe27301308612c0984b08612c2181308612c0984b08612c21859813b0604c758131d64e604c958934a604d2989325604c5993981321604c598132561eca5813296153984316604d3d8b31398404c78c009859804c59802760c38fe78c11583d3c6bb9c570261edbf737be16602610c25822b0e53809878c00990b0130d632604d16604c2cc19809810b0008c098166002606c0981b02601b01302302608c0d88b03605981b0260000042c4562cc09b530278c02cc09b132560b30269eca5820598134f60042c75812173ec02173ec09a53042c0d92b0008c09a73042c098b30131660262cc00981b02606c0994b042c0d92b006c04c08c0982303622c57dc77381b02600042c04c08c098230a304604c06c0981b08b03622b04101301e3000134e601302cc0139f608c099c77146004c3599302606c1e8e35bce27813036df7813116002cc858013000000f18134e622b16604da9813c6016604c0f60358130f186b00598136262cc9586b4f62cca580000005981984306610c0980d813000002cc09806c0185300614c0181dee349c02cc2980181b00604c1e3000c0cc01813000d15804d0063c6045600d3d8456003636000c190694cf1a533c694c8acf1a45980375edb3b23ec73890678c94cf195ef4fdcedf345c2bdc59922e2418b34a62ccf18019f166003a2b081303c6000008422b16604da99e302cc04c35b22e04c8ac1ad7a70261e30d6079f8d670711ce179be737ae00000002cc1986b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := rdLv WT 10 48 0x1dc2400c0292801000ea81dc2400ddb00801001c770900376c02004003aa077090030080197c003aa0770900300a5e004003aa0770900300801000f071dc7a00c02004003a9c771fc24008010018771fc241e8020040071dc2400c02004005cdc770907a00c02004005ce0777682400c020040071ddda0907a00c020040081dc241e803008010011e81de470907a00c020040081dc2400c0200400499c770907a00c020040049a02400c0200400234ea71dc2400c0200400234ea80907a00c0200400235c7709003008ef0040071dc2400c023bc010008d81dc2400c020063e0008d81dc2400c02900010008d81dc2400c020047961dc2400c02004001e5c7709003008011e48d71dc2400c02004001e48d81dc2400c02005ef235c770907a00c0200400446077090030040023511709003008010008d445c7709003008010008d446077091b100c020040071dc2400c026000061dc2400c0260000445c77090030080160000446077090030097f001877090030097f0011171dc2400c025fc010011181dc2400c020051361dc2400c020040044dc77090030080144d1171dc2400c020063a445cb71dc03008010013971dc8c00c020040062dc772300300801001c770908c00c02004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 4386 977 0 0x26216009d8301310b000981b02606c09804401b01301b111b82ac098ab10b0098b3013b06006c098ab0262ac004c06c04c2ac09a7300642c098eb0062cc09a730062cc098eb5830264ac01a5302694c0192b02600c216026160c0980302600c09885803602600c298030a600c2980329600c9580329600c958b8391ff00196fe06c01929e04c058316617dc018b320000c013b060131d6001303604c0d80988580260001b01301b02602ac098ab0262cc026085801b0062ac00c06c05801b10b01b02601b32603621603602604604c1181b116000d8ab03622c1981b0160d606c0583180d801885806c8580302652c1560060361ac01b32601b1d603602604604c1181b116003621603604c006c5581b1160cc0d80ab0362ac00d92b00d800010b0860cc2ac19c32e0858430661560cc4630858430661560cc4632dfea1fa3eeb6cc07042c198255802ff8023f0002160cc758331660cd398858334a62160cc95817dc42c198b310b06652c42c1992b085833000273085800981b02606c09a7308581b01302302608c0d88b16ef23de06c09810b01302302608c2183304604c06c0981b0860cc0d80120c410b006c033026090694d3984a680bde674e6929a0e9fc8336eece3a73494d120d74f5b9d42f479cec72ffc5bb96bedac9474e6dac94d120c2f78417045edac02f01398100120c4e63cee04c24c08c09a418e9b81321f7439e139813339e08c24c08c35813023026438e86bc9cc04d6df0d68ef9d7e04c5b789cc0983302308604c08c09a730270cf8236d64e602610c1981306610c19843004c01e304604d398045600f18098118098118130f18230000000b39069cc16604c85822b0b30263ac01e3016604d8992b0598134f652c102cc09a7b02cc0004604cf1881193980e97809a730098b30098230260460130460260464e60139f6009c8300990b0139f6008c09886b0264c9809a10c099b58330131d600c5981321600d39827d8b302642c018eb398ef83cfb01301b02694c0992b00694c0192b008c09a7301300613980304fb747c0980302600c09806c0194b0064ac0194b0064ac04c08c0182300614c5b5c8e3800cb6703600c93f0262cc2f3803166401827d80304600018eb009cfb0009c830745c013166002302627d8811939803a4e0269cc0269cc02608c09811809811804c1180981181300608c018130001192b102307b0230d600c118032730261ac11804d3983582325606b3abc1187b00608c01939808cc98011813296004604c11a04c42182336b0660463ac04664c0001192b0001194b102307b0461ac08c098230d614c08c359930261ac11801329604c298234e606b32608c3d83302306b0230d6023006d60470c78433cde08c2183302306636b04610c08c218330230666d6a8c1196cf509d1bf5465f7a730660469cc2185a3036b06610c19881e10c1984306610d3982321608c1d608db58231d608c21608c958234a608d2982325608c59833179c11a0cc598232560cca58232960cc95823273066001186d6204608604606604608608c198118335b1d1b70234e604c19809a730330469cc0cc04cdac08c3ac011813166004604c118330260cc11833046026000058316b7220e06c0980b0604c06c09821f21606c098eb0263ac2c181310b01b32604cc981b0270bbc14f043c0be811c8588fe2730ab0262ac098b30098b3006c09a2ac098ab1b3c0991580269cc02603604c216003600980d8004c11851800d81385bc8581310b066009824c098ab0006c018430030268ac04ec1a730b062ac0984e62c18e878132731664e604c598132c180985580f604cb061ec09ad5e1ed0ff38dc04c2184b02644e609610c2584302610c2581309610c258434e604c758131d69cc04c598131d604e4193980930273ed398130f664c09993215f827c0273009a7300b062ac009bace02c18134e604c858131d604c2730264ac55a5302694c5592b0262cc0990b02760c098b30130d6cb781305f3c5830d604d6a70d68679c2e04ca58132561aca586b25616ae59f83324dc0980b06177c198131664198b30fde042e0cc35809a730098ab004c01960c0262cc04c12604c5580130060098030a62d3c0980308600c0989cc0269cc098032c1804c7580986b42fe81fe05702680fc1980981b0f60001b01300614c0185300614c0000301b0061ac02c0180b06300327300192b00329640de203700601b0f6001b01300614c0185300614c0030130000301b0068c9803296dd600325600309cc819c00c9ec0185527324bf3402ef2ba73765d5d072bf336decb3a7360dd57c72bf35cfd69f505d0c7383cbdf4e61abbf34e6aa53f3495f0c7d5421a21684300fcc018b300610c018b30062cc018b30062cc2188580361600d8580361600d858b4b90bf00303573f30069cc207f700022b80c7c041e7e6009c01a7300642c2182cc21a00c758431d600c7ef0864ac01a5308694c0192b08610b006fcc018b30064ac0194b00652c0192b006089cc04c06c04c2ac09a02709cc00980302600c09806c04c0185300614c01853168f216e0062d1c4e604c0184300604c0184300610c00030849cc01bf31c0c3cae212730069edf9a73208600065a381b0064e604c00c2180302600c2180308600019f981b00616604c00c2180302600c218030860003010c90063f3000187e600c9cc00c59803113980980d8098558132162cc42c018b3002600c0980302601b01300614c0185300614c5a1c8578019f989cc0980308600c0980308600c21800061664098eb0063ac9cc01b530fcc49b53006216401a7b0069ec9cc01865efcd398030002302678c408c0001304604c08c02608c04c08c09cfb00990b00990b0139f6008c02700786b0267f9cc9809bf7e10c099b583300004604c03602604604c1181b11606c0980d80981181304610c2582303610c2581b00009cc00000042c25813789d3990b02622b002600c0980301300614c0185300614c018045600c0983c60001804c01878c01885800341660068ac00007e9c01e17459800980d81321604c2cc004c0d81303604c0b3f884b80d81300606c0180980d8004c11851800d8134598130598004c1e30ffb87f3c0d813006fcf8430267e600c77fc02610b0131d604c21604d398130b3057311582302694c22b0464ac0008ac098b30263ac0981e301302301302302652c0992b04652c1192b02657304608ac04c08c04c08c098b322b0462cc118fae04d5cc198230b306604c0ff8330d68ac510b25691592b442c22b078c5980018992b4f6c4c5982162cd1587e722cc9581666262cc9580008c0990b0166004c0d81303604c03602604604c1181b11606c0b303604c0000085808ac01e3016604d3dbf8e3ece07d1c0b30006c04c08c0982303622c001b01302302608c0d88b0006c22c06c22c0d80186b00b03602c18c0b31fc703616600c0994b0367d7c5981b3e7e00c06cc98a21652d1932968859158c983c62cc27b064c14b166c4c0000027b0001181321602cc00981b02606c09806c04c08c0982303622c0d816606c098000010b11585981332600f180b3026c4dfc71f5702cc09a7b02cc001b01302302608c0d88b0006c04c08c0982303622c001b08b01b08b01b22b193078c0364ac40d807d3c5981b13d88ac510b3c69159e353c9e42c22b078c59b78e216c7fb04e456bdf94f19677503d07f37bc5982162cd15922ccf181664842c21841322b3c600016610b086bcc8ad7b74135e678c02cc02160b345607df104c16678c00b300fb8007c010b0598eb03eb82cd2982cc958002cca582cc9582cc2180008c0990b0166004c0d81303604c03602604604c1181b11606c0b303604c00001e4f216022b0078c05050598134f60b30001181321602cc00981b02606c09806c04c08c0982303622c0d816606c098000010b1158598131d600f180a0b30264f6018b810b02694c10b00720c042ec18085a2b02600c0980302664c10b3c7e00d80304600c298b3390770030000001cc72160000004fb1d17442ca59f6f2f885bc0e972fcb3edbbf10b63dd54b3ed737597d40741bcde72f5c59b849789242e7d85d707fe079c00b8858139069f610b1e7f02792c10b0073ec0c964118133cbe0216f0f801300604c01813791c10b3c6e00d80981180304600c298b2b906700300021604c0182300604c018a300608c00039f604c216745c098eb02610b0269cc098858009f604d298136a73ec9582354a608c958013761c4fb397e04d398131669f604c5989f602604604d81713ec11af5e04ca581325608ca582325604c9f608c09ac9e1ad05f377c098b2f092710b4fb04642c118f9e04c598134118b30463e38134fb06608c2e7833026077c1986b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := rdLv WT 10 1 0x770900300a4a004007
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1098) (nx := stop_x_7) (rdH 225 8 11 120 1098 0 0x8ac446e02603602615604c59813085845605981303604c0d8134e60b302720c85822b0b30263ac01e3016600d8098558130f181b00598136262cc9581b4f62cca5800000005981b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4 ++ stop_d_8_5 ++ stop_d_8_6 ++ stop_d_8_7 ++ stop_d_8_8)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 385 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 10 27 0x770900300801000ea71dc241e80300801001c7709003008010008d71dc2400c0200400445cb71dc2400c020040071dc2400c0249001001c7709003008010003471dc2400c020c801001c7709003008010017071dc2400c020040029dd3c1dc2400c020040071dc2400c020050b001c7709003008010003071dc2400c0200466001c7709003008010000a71dc2400c020003861dc2400c02004000e1c77090030700200187709003070020040071dc2400c0200472001c7709003008010007371dc2400c020040021dc770900300801000af71dc2400c0200400011c7709003008010001271dc2400c0200400065c770900300801000067
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 385) (nx := stop_x_8) (rdH 225 8 9 2883 0 0 0x179e0120eddedbd4ee42e8bc04838c78bf40b90b7cf0120db9da7d8bd69d49d21c87e1bf90b0120c48e18f06390b03f0bcf0241b532cd3964dc85b1353d90b4f6b13242d3d90b4f62972165e7802000054836a6b6758bd37d33a73095f90731e5591f4e6241c5ba1de03e01d3989069ed39b1353dac4d39920cdbed2ec4eb3ea3e8fe43742f6d66ee9cc4834f69cd53db6b27f4e6023f0c382fdb581b96c1a9ccdb62c1bf3b0fb07affa5fa57a0f4e737eb072ae6db7e686f7ef4e6efeb06e6e6db36bb47b0fab3a77a3b909d07df99b7a737e760c5ee02370bf82ddf9817de3a0f4e6b20d39c83b0731e9cda986db6a69cf21d2fd2bb1353da734f6b134e6aa9ed39b534f6bf31bf4e68ac42dd86216ae645678d5a4f2173fe11583c62ce2bc42df1dddc8adcbcd8678cd0ec2eabe9ce2cc10b1668ac5de8262ccf1802bc59813e43a4f216a2b9062ce41a2b937166d4c6c33c6d4c59de39ff166b1354f62cd4f6ac4ca8b34f62cda9a7b424e2ce93f6190b320e7dcd390b906559f6885ab21b53643216d4d90c42c4fb7674bfb6e95d521744f43f42f36e9f729e6437669ed62642d3d90b626c53885bdfbb7a7db93990dd9b67b3fb07aaba6fa37a7b0eb90b4f644170d9c42e7d8b9c3b311785dc14e42c07ca2b4e65e34a322b3c741e9ce7fca88ac1e3167b6d4e6a2b9062ce41a2b91f166d4c5e33c6d4c59ec3459a19df9d39bb3915b8f978cf199dd81d53d35c59a7b166ac4d54f6b13103c59a731668ac5be6b62ccf181669ec8b34f610f027c5980b80090694560917044fc2fbefbdb80906d8e66f5ff54753f4cf4c74564078e66be2418089e39a2b04bc7300f4aa2b548b80120d15b1345653da2b626a8ad3dc734f68ac69d040241a2b3c6916722e120d15878ca95166402408978577d77af0717120cf1b5f999d7dd4dd4bd2fd2dc59a7b166ac4d54f6b130ffc599ab82418b33c6059a7b22cd3d83fc08f16600e5326a73365abd8c994b2a73464d36594b84f0000bde000009ec52cc4c49eca5c8327b296d4c6cb0840013d94baa6216eab10b154c95a216aaa69aac95a00018992b4af4f64ac7ee1a7885d5316ba0d90b25621f0b7827b162720c85c83313216d4c6ab0840562642d3d90b6a69ec0c4c85c8309ec8c9a216b8ec27b216d4d8ec42d3cc64ca5a053da216a32698eca5807a7000bce000000013d99269ccbb624992b2a73524d2ed92b040031325694e9ec95a7b162720c95c83313256d4c5db08418992b1f79f3a7b3474e69ee498b3cd8d3d92b10ba7b167016269ecc4c958002a8120ca584f720c002ef8000002127b296c4d3d806418210004f652c001541120c9599325664c95a7b120c0093e213132564f609061098992b4832563df4f667e09069ec95883c2be09ec95a64d3d98992b264d35dab58c994b4945632683c62cc00175c00000042127b16720c9ec59b531aec9ec59b134f62cef98013d8b3342d331815550b4cc61eb8cde11d0b1638081e118aba589aa16c4ccc6c4ef9a4ba47a9846c4cd0b4cc6055542d33192b426264ad4f650b313256198c224ba478c4c958f3c65e9ee858afd08d3d92b0ffa7b14f6260874f708c210b139064ae4198992b6a633192b6a64ad3d814c4d3d92b6a69ec6264accd34be6269bc3253db34d3da92f9955534d4be6f0d25f31a478f1c64e9ee698adc3c300fba7b147264d2f9a698c994b1093d94b4830513d9be627b2966a69eca5aaa8c9a97cca59898424f652e6993d93265f327b296f0c05119c000000009eca2b4ba69164564ad211583c62cc000110989945720c59c83313166d4c5d3256d4c5993d8b3cc66264ac77e31f1668ac55e7262cc95816609ec8b34f66262ced1a216a006a6a485aad1a1a9a7b485953dda34f686a6553da02ff01538004fda9813d90b590642e41da3297216035328eb9449c85b13427b62642da997f90b4e6885a9cc00d4d4e6485a7352ad0d4d39a216a734f72ad3da1a9954f685fe0001ef003f9a984f6485c834e720c8593fa7301a9a734858dfa73485887a7362642c4f642d89a736a690b0001544830d4ca7b44830d4caa7b486a69ed20c003ce007735327b4a8eb5001a9a1a751d61feb131d627b1d6c4d4831d66cda01a9a459ab362cc6a62cc94f766d3da1a9954f62cc10206a627b0678b309ed2a5459c83b3720c59a806a64f62cd898b313d8b3626b530cf166515a0d4c8acf1a422b078c59929ec8ad3534f678caa7b16640000cf00379a993daa54a2b9062ce41a2b45980d4c5993d8b3589a894f6c4c59b5345993268353193296aa8c9a35329600040102004010849eca5c8327b2960d4c21004f664da35302aa9368d4c9580018980000004f66264f662627b9064f66264ac06a64f66264f6626027b) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 27 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0x1dc2400c02004006
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 27) (nx := stop_x_9) (rdH 225 8 5 62 0 0 0x1906972c0aaa41a5cb2aa906972caaa4b539064092d4d) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6655471430554287618
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127150__k13

theorem PEqualNP.Outside.V_meta_127150__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6655471430554287618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6655471430554287618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127150__k13.upper, PEqualNP.Outside.V_meta_127150__k13.lower⟩
