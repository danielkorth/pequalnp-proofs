import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127144__k13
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
def rdSt (t : List (List Nat)) (b : Nat) : Nat → Nat → List Nat × Nat
  | 0, x => ([], x)
  | n + 1, x =>
    let s := bif Nat.beq (Nat.mod x 2) 0 then 4 else b
    let y := Nat.div x 2
    let r := rdSt t b n (Nat.div y (Nat.pow 2 s))
    (tabG t (Nat.mod y (Nat.pow 2 s)) :: r.1, r.2)
def rdLv (t : List (List Nat)) (b : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n + 1, x =>
    let r := rdSt t b (Nat.mod x 16) (Nat.div x 16)
    r.1 :: rdLv t b n r.2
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

def WT : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffffcccccccc,0xffffffff00000000,0xffffccccffffcccc,0xffff0000cccc0000,0xff000000ff0000,0xaaaaaaaa88888888,0xff000000ff000000,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0,0xffff0000cccc,0xff00ffffcc00cccc,0x3333000033330000,0x3030303030303030,0xf0f00000f0f0,0xff00cc00ff00cc,0xeeeeeeeeeeeeeeee,0x5555555544444444,0xff000000ff330000,0x5555000055550000,0xff00ff00cc00cc,0xf0f0f0f0c0c0c0c0,0xaa00aaaaaa00aaaa,0xf0f0f000f0f0f0,0xffffff00cccccc,0xff00cc00ff00cc00,0xaaaa0000aaaa0000,0xf000f000f000f0,0xaaffaaaaaaffaaaa,0xff000033ff0000,0x303000003030,0xff000000cc0000,0xffffaaaaffffaaaa,0xf0f0f000c0f0f0,0x5500550055005500,0xff00ff00cc00cc00,0xfcfcccccfcfccccc,0x5555000077770000,0xff000000cc000000,0xffffffffffff0000,0xffff0000,0xf0f00000c0c00000,0x3333333300000000,0x5050505050505050,0x5500555544004444,0x5555444455554444,0xfff0f0f0fff0f0f0,0x55ff000055ff0000,0xa0a0a0a0a0a0a0a0,0xf0fffff0c0ccccc,0xf030f000f030f0,0xaa00aa00aa00aa00,0x3333333333330000,0xaa00aa22aa00aa22,0xeeee0000eeee,0xaa00aaaa88008888,0xaf00af00af00af00,0xff50ff50ff50ff50,0xaaaa0000aaaa,0x5555444477774444],[0xf0f00000f0f03030,0xff00fff0ff00fff0,0x55ff555544cc4444,0xccccccccffffcccc,0xfff0fff0fff0fff0,0xff00ffffff00ffcc,0xffcccc00ffcccc,0xffcccc33ffcccc,0xc0c0c0c0c0c0c0c0,0xff00ccccff33cccc,0x33330000,0xcccc0000cccc,0xf000f000f000f000,0xffffffffffffcccc,0xf0f0f030f0f0f0,0xaaffaaaa88cc8888,0xffaaffaaffaaffaa,0xaa00aaaa8800aaaa,0xffffcccccccccccc,0xff000000ff00,0xaaaa8888aaaa8888,0xaaffaaeeaaffaaee,0xff00ccccff00cccc,0xffffff00ffffff00,0xffffaaaa,0xf0f00003f3f0000,0x5555ffff4444cccc,0xf0f03030f0f03030,0xc0c0f0f0c0c0f0f0,0xccffccccccffcccc,0x3030000030300000,0x5050505070707070,0xcccceeeecccceeee,0xff000f00ff000f00,0xffffcccc,0x50ff000050ff0000,0xff00ff33cc00cc00,0xfff0f0f0fcf0f0f0,0xffffeeeeffffeeee,0x5555000044440000,0xaaaaeeeeaaaaeeee,0xaaffaaaa88ff8888,0xaaffaaaaaaeeaaaa,0xeeeeeeeecccccccc,0xfff00000fff00000,0xfff0fcf0fff0fcf0,0xaa00aa00aa00aa,0x4444444444444444,0xaaaa0000bbbb0000,0xccccfcfcccccfcfc,0xe0e0e0e0e0e0e0e0,0xff000000ff003300,0xf0303000c03030,0xff00aa00ff00aa,0xbabababababababa,0xff00aa00ff00aa00,0x5555555555550000,0xeeeecccceeeecccc,0xffffaaaacccc8888,0xffffaaaaffff8888,0xf0303000f03030,0xff33ff00cc00cc,0xa0aaaaa0a0aaaaa,0xeecceeeeeecceeee],[0xff00aaaaff00aaaa,0xffccccccffcccccc,0xf0f00000f0f0000,0x5555aaaa5555aaaa,0xaa00aaaaaa22aaaa,0xf0f01010f0f01010,0xf0000030f03030,0xee00eeeeee00eeee,0xf0f0f0f0c0c0f0f0,0xfafafafafafafafa,0xfff00000ccc00000,0xffff3030ffff3030,0xaaaaaaaa,0xf000f000f000f00,0x5050f0f05050f0f0,0x55ff44cc55ff44cc,0x55ff55ff44cc44cc,0x8888888888888888,0xaaaaaaaaaaaa0000,0xaaffaaaabbffaaaa,0xcccc0000cccc0000,0xfff0f0f0fff3f0f0,0xfffff0f0fffff0f0,0x2222222222222222,0x5500550077007700,0x55ff555544ff4444,0xa0a00000a0a00000,0xaaaaffff8888cccc,0xb0b0b0b0b0b0b0b0,0xddddccccddddcccc,0xf0f05050f0f05050,0xfafaaaaafafaaaaa,0xaa00aa00aa22aa22,0xaaaafafaaaaafafa,0xccffccccffffcccc,0xddddccccffffcccc,0xf0f0f0f0f0f00000,0xffccccccffffcccc,0xffffeeeecccccccc,0xcc00cc00cc00cc,0xf0f0f000c0c0c0,0xff00cc33ff00cc,0xffffff00ffcccc,0x1010101010101010,0x50ff40cc50ff40cc,0x5500000055110000,0x55ff000077ff0000,0xaaaa0a0aaaaa0a0a,0xaaff0000aaff0000,0xaaffaaee88ff88cc,0xcc0ccc0ccc0ccc0c,0xffffffffaaaaaaaa,0x222200002222,0xff00ff00ff0000,0xc0c0c0c0c0c0c0c,0xc0ccccc0c0ccccc,0x5050000050500000,0x5550555055505550,0xaaffaaffaaeeaaee,0xddffccccddffcccc,0xeecceecceecceecc,0xeeee0000eeee0000,0xf030f030f030f030,0xf0f0f0f000000000],[0xfcfcfcfcfcfcfcfc,0xff00cc00ff33cc00,0xff00ffffff00cccc,0xffff000000000000,0xf0f0f0f0,0x505000005050,0xf0f00000c0c0,0xf0f03030f0f0,0xcccccc00cccccc,0x50ff505050ff5050,0x5500555555005544,0x55ff55dd44cc44cc,0xa2a2a2a2a2a2a2a2,0xaaa0aaa0aaa0aaa0,0xaaaaaaaa00000000,0xaaaaffffaaaaeeee,0xaaeeeeeeaaeeeeee,0xaaffaaee88cc88cc,0xbabababab8b8b8b8,0xbbbbaaaabbbbaaaa,0xe0e0e0e0c0c0c0c0,0xf0f0f0f00000f0f0,0xfafafafaf8f8f8f8,0xff00eeeeff00eeee,0xff00ffaaff00ffaa,0xff00ffeeff00ffee,0xff50ff50ff70ff70,0xffccffccffccffcc,0xfff0fff0ccc0ccc0,0xffff3333cccc0000,0xffffaa00ffffaa00,0xffffffff33330000,0xf0f0,0xa0a0a0a0a0a0a0a,0xe0eeeee0e0eeeee,0xf0f00000c0c0000,0xf0f0c0c0f0f0c0c,0x1111000011110000,0x30f0303030f03030,0x3300330033003300,0x3333222233332222,0x50f0505070f07070,0x50ff50ff40cc40cc,0x5500000077330000,0x5555101055551010,0x5555555555005500,0x55ff000055dd0000,0x8888aaaa8888aaaa,0x8a8a8a8a8a8a8a8a,0xa0a0f0f0a0a0f0f0,0xaa00aaaaaa00aa88,0xaaffaaff88cc88cc,0xaf00af008f008f00,0xafaf0000afaf0000,0xcc00cccccc00cccc,0xecececececececec,0xeeffeeeeeeffeeee,0xf0f0c0c0c0c0c0c0,0xf0ffc0ccf0ffc0cc,0xfafac8c8fafac8c8,0xff005500ff005500,0xff00fff0cc00ccc0,0xffaa0000ffaa0000,0xfff0ccc0fff0ccc0],[0xffff0f0fcccc0c0c,0xffffeeeeffffcccc,0xffffffff0000f0f0,0xf0f00000,0xff00ff00,0x333300000000,0xf0000030f00000,0xf0f3f3f00000000,0xf0f3f3f0c0c0c0c,0xf0fcccc3f3fcccc,0x1133000011330000,0x3030303000003030,0x5050707050507070,0x55ff444455ff4444,0x7070707070707070,0xaa002222aa002222,0xaa00aa2288008800,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa8888,0xaaffeeee88ffcccc,0xaaffeeeebbffcccc,0xafafafaf8c8c8c8c,0xeaeaeaeaeaeaeaea,0xf000f0f0c000c0c0,0xf000f0f0c000f0f0,0xf0f0a0a0f0f08080,0xf0f0a0a0f0f0a0a0,0xf0f0f0f0f0f0c0c0,0xfafaaaaaf8f88888,0xfafaeaeaf8f8c8c8,0xfcfccccccccccccc,0xff003030ff003030,0xff00aa00ff33aa22,0xff00cf00ff00cf00,0xff00ff30ff00ff30,0xff00fff0cc00fcf0,0xffaaaaaaffaaaaaa,0xffaaaaaaffbbaaaa,0xffaaffaacc88cc88,0xffaaffaaff88ff88,0xfff00000fff03330,0xffff5555ffff4444,0xffffaaaa00000000,0xfffffffff0f00000,0xfffffffff0f0c0c0,0xffffffffff00ff00,0xf0f0c0c0,0xffffeeee,0x330000003300,0xa0a00000a0a0,0xcc0c0000cc0c,0xfff00000fff0,0xffff00000000,0x30303000003030,0xf030f000c030f0,0xff00ff00ff00cc,0xff333300cc0000,0xffff0000ffff00,0xa8a0a8a0a8a0a8a,0x2222000022220000,0x3030f0f03030f0f0,0x30f030f030f030f0,0x3333330033333300,0x5050000070700000],[0x5050404070704040,0x50505050f0f0f0f0,0x50ff50ff50ff0000,0x5454444474744444,0x5500551144004400,0x5550555077707770,0x5555777744444444,0x55ff000044cc0000,0xa0a0b0b08080b0b0,0xa0a0f0f08080f0f0,0xaa00222288002222,0xaa00ffff8800cccc,0xaa00ffffaa00eecc,0xaaaa8888bbbb8888,0xaaaaaaaabbbb8888,0xaaaababa8888b8b8,0xaaaaccccbbbbcccc,0xaaaaeeee8888cccc,0xaaaafafa8888f8f8,0xcc00cc00cc00cc00,0xccccccccffffeeee,0xccccffccccccffcc,0xceceeeeececeeeee,0xe0e0c0c0e0e0c0c0,0xeecceeeecccccccc,0xeeffeeeecccccccc,0xf0000000f0303030,0xf0f0c0c000000000,0xf0f0ccccf3f3cccc,0xf0f0f0f050505050,0xf0ff0000f0ff0000,0xfafa0000fafa0000,0xfafaeaeaf0f0c0c0,0xff00ff00ff000000,0xff303030ff333030,0xfff0fcfcfff3fcfc,0xffff00aaffff00aa,0xffff00ffcccc00cc,0xffff5050ffff5050,0xffff5555cccc4444,0xffffcccc00000000,0xffffff00cccccc00,0xffffffccffffffcc,0xfffffffffcfccccc,0x22222222,0x30303030,0xbaba0000baba,0xe0e00000e0e0,0xecec0000ecec,0xf0300000f030,0xffaa0000ffaa,0x33000000330000,0xaaaaaa00aaaaaa,0xff005500ff0044,0xff00aa00cc0088,0xff00ee00ff00ee,0xff33ff00ff00cc,0xff55ff00cc44cc,0xfff0ff00ccc0cc,0xfff0ff00ccf0fc,0xffffff00ff0000,0xa0a2a2a0a0a2a2a,0xccc0ccc0ccc0ccc,0x1010303010103030],[0x10f0101030f03030,0x10ff101010ff1010,0x22a222a222a222a2,0x3030101030301010,0x3030303030300000,0x3300000033000000,0x3300333300000000,0x3333101033331010,0x3333333330300000,0x44cc444444cc4444,0x44cc44cc44cc44cc,0x4c4c4c4c4c4c4c4c,0x50504040f0f0c0c0,0x50ff000040cc0000,0x50ff000070ff0000,0x50ff40cc70ff40cc,0x50ff50dc50ff50dc,0x50ff50ff50dc50dc,0x50ff50ff50ff40cc,0x5500555044004440,0x5500ffff4400cccc,0x5510101055111010,0x5555101077773030,0x5555555555554444,0x5555eeee5555eeee,0x55ff00ff55dd00cc,0x55ff555555ff0000,0x55ff55dd44ff44cc,0x55ffffff44cccccc,0x5a5aaaaa5a5aaaaa,0x5f5f00005f5f0000,0x8080808080808080,0x8888cccc8888cccc,0xa0a08080a0a08080,0xa0a0a0a080808080,0xa0f0f0f0a0e0f0f0,0xa8a88888a8a88888,0xa8a8a8a8a8a8a8a8,0xaa000000aa220000,0xaa000000aa222222,0xaa00aa228800aa22,0xaa00eeeeaa00eeee,0xaaaa000088880000,0xaaaa0000aaaa2222,0xaaaa8a8aaaaa8a8a,0xaaaaaaaa8888aaaa,0xaaaaaaaa8a8a8a8a,0xaaaaaaaaa8a88888,0xaaaaaaaaaaaafafa,0xaaaaaaaaffffaaaa,0xaaaaffaaaaaaffaa,0xaafaaaaabafababa,0xaaff88ccaaff88cc,0xaaffaaaabbff8888,0xaaffeeeebbffeeee,0xaf000000bf330000,0xaf00af00bf33af00,0xaf00ffff8c00cccc,0xaf00ffffaf00efcc,0xafaf8c8cafaf8c8c,0xbaba0000baba0000,0xc0c0e0e0c0c0e0e0,0xc0ffc0c0f3ffc0c0,0xcc00ff00cc00ff00],[0xcccc8888ffffaaaa,0xcccccccceeeeeeee,0xccccccccfcfccccc,0xcceecceecceeccee,0xcfcf0000cfcf0000,0xd0d0c0c0f0f0c0c0,0xd0d0d0d0d0d0d0d0,0xd5d5c0c0f7f7c0c0,0xdcffccccdcffcccc,0xdddd0000dddd0000,0xe0e00000e0e00000,0xececccccececcccc,0xee00eeeecc00cccc,0xeecceeeecccceeee,0xeeffcccceeffcccc,0xefefccccefefcccc,0xf0303030f0303030,0xf0f01010f0f03030,0xf0f03030c0c00000,0xf0f0d0d0f0f0d0d0,0xf0f0e0e0f0f0c0c0,0xf0f0fffff0f0fcfc,0xf500f500f500f500,0xf5f5c4c4f5f5c4c4,0xf5f5f5f5c4c4c4c4,0xfafac8c8f8f8c8c8,0xfcfcfcfcccccfcfc,0xff001100ff001100,0xff003333cc000000,0xff00dd00ff00dd00,0xff00ee00ff00ee00,0xff00ee22ff00ee22,0xff00ff00ff33ff00,0xff00ff22ff00ff22,0xff0aff0aff0aff0a,0xff33ff00ff33ff00,0xff444444ff774444,0xff500000ff700000,0xff50cc40ff70cc40,0xff550000ff550000,0xffaaaaaacc888888,0xffaacc88ffaacc88,0xffaaffffeeaaeeee,0xffc0c0c0fff3c0c0,0xffeeccccffeecccc,0xffff000055550000,0xffff0000ffffaaaa,0xffff00ffffff00cc,0xffff1010ffff1010,0xffff2222ffff2222,0xffff5500ffff5500,0xffffa0a0ffffa0a0,0xffffaa22ffffaa22,0xffffeeccffffeecc,0xfffff0f0ffffc0c0,0xffffff00ffffcc00,0xffffffff00005050,0x30300000,0x33332222,0x50ff0000,0xbbbbaaaa,0xaaaa0000fafa,0xeeee0000cccc,0xeeee2222eeee],[0xfafa0000fafa,0xffcc0000ffcc,0xffff0000ff00,0x33333300000000,0x55000033770000,0x55ffff0044cccc,0xaa000022aa0000,0xaa000022aa2222,0xaaaaaa00888888,0xaaaaaa0088aaaa,0xc0c0c000c0c0c0,0xeeeeee00cccccc,0xeeeeee00cceeee,0xf0303030f03030,0xff00aa00ff0088,0xff00cc00cc00cc,0xff00ee00cc00cc,0xff33cc00ff33cc,0xff44ee00cc44cc,0xffaaaa00ffaaaa,0xffaaff00cc88cc,0xffaaff00ccaaee,0xffcccc00cccccc,0x303333300000000,0xa0affff0a0acece,0xf00ffff0f00cfcc,0xf0f0c0c3f3f0c0c,0xf0f0f000f0f0f00,0xf0f3f3ff0f0c0c0,0xf0fefef0c0ccccc,0xf0fffff00000000,0x1010101030303030,0x1010f0f01010f0f0,0x1033000010330000,0x1100111100000000,0x1111111100000000,0x2222aaaa2222aaaa,0x2a2a0a0a2a2a0a0a,0x3030303000000000,0x3322332233223322,0x3333000033332222,0x3333000033333030,0x3333000033333300,0x3333110033331100,0x3333111133330000,0x3333220033332200,0x3333333333003300,0x4400444444004444,0x44ff444477ff4444,0x5050000073730000,0x5050404073734040,0x5050a0a05050a0a0,0x5050f0f04040c0c0,0x5050ffff4040cccc,0x50f0f0f050d0f0f0,0x50ff000050dc0000,0x50ff505040cc4040,0x5454545454545454,0x5500000055000000,0x55000000ffff0000,0x5500111144000000,0x5500555044005450,0x5500555555000000,0x5500eeee5511eeee],[0x5544444455554444,0x5544554455445544,0x5555444444444444,0x5555550055555500,0x5555555555000000,0x5555666655556666,0x5555a0a05555a0a0,0x5555cccc7777cccc,0x55ff44cc55dd44cc,0x55ff55dd55ff44cc,0x7070505070705050,0x8a8aaaaa8a8aaaaa,0x9999aaaa9999aaaa,0xa0a05050a0a05050,0xa0f0f0f080c0f0f0,0xa0f0f0f0a0f0f0f0,0xaa00222288000000,0xaa00aaa088008880,0xaa00aaa08800a8a0,0xaa00eeee8800cccc,0xaa00eeee8800eeee,0xaa0aaaaa8a0a8a8a,0xaa0aaaaa8a0aaaaa,0xaa88aaaaaa88aaaa,0xaaaa0000fafa0000,0xaaaa5050aaaa5050,0xaaaa5a5aaaaa5a5a,0xaaaaaaaa8a8aaaaa,0xaaaaaaaaaa000000,0xaaaaaaaaaaaa0a0a,0xaaaaaaaabbbbaaaa,0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa,0xaaaaeeee8888eeee,0xaaaaefef8888cccc,0xaaafaaaf888c888c,0xaabbaaaaaabbaaaa,0xaaeaeaeaaaeaeaea,0xaaffaaaa00000000,0xaaffaaaf88cc888c,0xaaffaaeebbffaaee,0xaaffeeee88cccccc,0xb0f0b0b0b0f0b0b0,0xbabababa8888baba,0xbabababababa8888,0xbb33aa00bb33aa00,0xbb33aaaabb33aaaa,0xbbaabbaabbaabbaa,0xc0f0c0c0f0f0c0c0,0xc0f0f0f0c0f0f0f0,0xc8c8c8c8c8c8c8c8,0xcc0c0000cc0c0000,0xcc33ff00cc33ff00,0xcccc0c0ccccc0c0c,0xccccc0c0ccccc0c0,0xccccccccfcfcfcfc,0xccccccccffccffcc,0xccccffeeccccffee,0xccccffffcccccccc,0xccccffffccccffcc,0xccff0000ccff0000,0xcf0f0000cf0f0000,0xcfcfffffcccccccc,0xd0d0f0f0d0d0f0f0],[0xdcdcdcdcdcdcdcdc,0xddccddccddccddcc,0xeaeaeaeac8c8c8c8,0xeaeafafac0c0f0f0,0xecec0000ecec0000,0xee00eeeecc00eeee,0xeeaaeeeeeeaaeeee,0xeecceecceeeeeeee,0xeeee0e0eeeee0e0e,0xeeeeccccffffcccc,0xeeeececeeeeecece,0xeeeeee00eeeeee00,0xeeeeeeee0000eeee,0xeeeeeeeeeeee0000,0xefef0000efef0000,0xf0000000f0300000,0xf0c0c0c0f0f0c0c0,0xf0f0000000000000,0xf0f01010c0c00000,0xf0f01010d0d01010,0xf0f05050c0c04040,0xf0f0ccccf0f0cccc,0xf0f0f3f3c0c0c0c0,0xf0f0ffffc0c0cccc,0xf0ff0000c0cc0000,0xf0fff0f0f0fff0f0,0xf0fff0ffc0ccc0cc,0xf1f11111c0c00000,0xf3f33333c0c00000,0xf4f44444f4f44444,0xf5f50000c4c40000,0xfabafabafabafaba,0xfaf0fafaf8f0f8f8,0xfafa0000c8c80000,0xfafa0000f8f80000,0xfafa0000fafa3232,0xfafafafac8c8c8c8,0xfaffaaaafaffaaaa,0xfcfcccccfcfcfcfc,0xfcfcfcfcfcfccccc,0xff003300ff003300,0xff00aa00ff008800,0xff00cc00cc00cc00,0xff00cccccc00cccc,0xff00eeeeff33eeee,0xff00ff00cc00ff00,0xff00ff00ff00cc00,0xff00ff33ff00cc00,0xff00ffaacc00cc88,0xff00ffaacc00eeaa,0xff00ffccff00ffcc,0xff00ffffff000000,0xff500000ff500000,0xff505050ff505050,0xff50ff50cc40ff70,0xff55aaaaff55aaaa,0xffcc0000ffcc0000,0xfff03030fff33030,0xfff0fcf0fff3fcf0,0xffff000000ff0000,0xffff00000f0f0000,0xffff0000cfcf0000,0xffff0000dddd0000,0xffff0000ff000000],[0xffff0000ffff2222,0xffff0000fffff0f0,0xffff0000ffffff00,0xffff0c0cffff0c0c,0xffff3030ffff0000,0xffff3300ffff3300,0xffffaa22cccc8800,0xffffccccccffcccc,0xffffcccccfcfcccc,0xffffccccddddcccc,0xffffccccffcccccc,0xffffffff00ff0000,0xffffffff50ff0000,0xffffffffff000000]]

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
def s0_d_2 : List (List Nat) := rdLv WT 10 1 0xc42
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
def s1_d_2 : List (List Nat) := rdLv WT 10 1 0xc43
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
def s2_d_2 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (85,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(85,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 4681 32767 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9404222468949967490
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (170,3,[1,2],true) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(170,3,[1,2],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 65 4095 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (51,3,[0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(51,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 1057 32767 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 2170205185142300190
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (85,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(85,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 4 4 4369 65535 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 5 0 0 0x0) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 10995706271387654296
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (240,3,[0,1],true) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(240,3,[0,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 1057 32767 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3182967604875373612
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (170,3,[1,2],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(170,3,[1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 1057 32767 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_d_3 : List (List Nat) := rdLv WT 10 1 0xc43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 4 0 0 0x0) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12172289627275438316
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_d_3 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9870352142957185274
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 72340172838076673 (ofL [1152921504606846975,15]) s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_d_3 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 0 1 1 0 0 0 0x0) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 200976200024851146
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (255,3,[1,0,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,3,[3,2,1],true),(255,3,[1,0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 17600780175361 36028797018963967 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_d_3 : List (List Nat) := rdLv WT 10 2 0x18853d10031c34
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (rdH 2 1 1 4 0 0 0xda) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 642335698118641898
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_d_4 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 1 1 1 2 0 0 0x0) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 10993454437213706384
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (240,3,[0,1],true) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (61440,3,[0,1],true) := mkSlice (w := 12) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(240,3,[0,1],true),(61440,3,[0,1],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 2047 5 11 17600780175361 36028797018963967 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_d_3 : List (List Nat) := rdLv WT 10 3 0x4189c9110e34c44400149234
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 3 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := rdLv WT 10 4 0x400c41bea801884bd500052622a00621235
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (rdH 2 1 2 14 0 0 0x1da32b33b6) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4 : 4 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (rdH 2 1 2 30 0 0 0xb0c0b0055) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 282605188830462956
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1285,3,[1,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (8738,3,[2,3],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1285,3,[1,3],false),(8738,3,[2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 511 7 9 18049651735527937 (ofL [1152921504606846975,7]) s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_d_5 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 32 0 0 0x180b06b00c2c) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12388465707974437868
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1285,3,[1,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(13107,3,[0,3,2],false),(1285,3,[1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 63 10 6 18300341342965825 1152921504606846975 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_d_3 : List (List Nat) := rdLv WT 10 2 0x36e830244418134734
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 2 1 1 0 0 0 0x0) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxHeartbeats 0 in
theorem s15_n_3 : 2 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := rdLv WT 10 3 0x400c439ea6dd0031150604c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (rdH 2 1 1 9 0 0 0xf344b) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4 : 3 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := rdLv WT 10 1 0x400c44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (rdH 2 1 2 26 0 0 0x5a4c2000b) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 38472513160261260
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3435973836,4,[4,3,2,0],true) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (252645135,5,[1,0,3,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
def s16_Z : List SliceD := [(2694881440,3,[1,3,4],false),(3435973836,4,[4,3,2,0],true),(65535,4,[0,1,3,2],false),(252645135,5,[1,0,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(3,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,7,9,10,11,13,15,19,23],[0,1,4,5,6,8,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 4194303 10 22 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_d_4 : List (List Nat) := rdLv WT 10 17 0x4b50620a75120d3b48a2aa2031145594062289042da53d6c389062288061ba1f55e780c41baab240620dd559280188a201037b155100bc9037a88060de3754480118aa890624015120d3948a2018379235
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (rdH 6 3 1 2 0 0 0x0) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 17 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := rdLv WT 10 14 0x90031053b0af120062312d120c45120062097612006214f61200654e46120c42daa2400c40fac20188375448018837584031037a890031037b09044cc451200621236
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 17) (nx := s16_x_4) (rdH 6 3 5 86 0 0 0x21c329901436d9d2c034b01abb61d60eb40d6b064e4e9ad871838c0c1e32864eb61a5a0806b6) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 14 = s16_d_5.length := by decide +kernel
def s16_d_6 : List (List Nat) := rdLv WT 10 1 0x2400c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 14) (nx := s16_x_5) (rdH 6 3 4 48 0 0 0xa9840d92d325a436434ca1ab620659) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1 = s16_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 180929629144664714
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (65280,3,[1,0,2],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (11141120,3,[1,2],true) := mkSlice (w := 17) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(3233857728,3,[0,3,4],false),(65280,3,[1,0,2],false),(11141120,3,[1,2],true),(3435973836,5,[0,2,3,4],false),(4278255360,5,[0,1,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(2,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,7,9,11,14,15,17,23,25],[0,2,4,5,6,8,10,12,13,16,18,19,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 6 6 4194303 10 22 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_d_3 : List (List Nat) := rdLv WT 10 1 0x1165221d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 6 3 1 0 0 0 0x0) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := rdLv WT 10 10 0x62ca44caa031659ce45100be993aa8a9f80be99413ecc44f6a825224489e5445f4c40d2a825224481a54402ca4246a23110e83f5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (rdH 6 3 1 4 0 0 0xbadd) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4 : 10 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := rdLv WT 10 24 0x12006216f6100c5948a20188bf5406203f12ea03129203f50099312922a00625244f2c8018949224b09003113cb0805f4c45100c44f6a2400c4332c801291224512004a448918403103483f6400c4a481a58403103494f6120c40d25b58483091206961200623176100c42460fd84800912123612006221d612006233f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 10) (nx := s17_x_4) (rdH 6 3 4 133 0 0 0x1601a931618f2601930604c18b560cb065865860581809969c31300b0033ea98060898201a6170c0ba44c386a62) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5 : 24 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := rdLv WT 10 14 0x1200621056120183118403101fa880264c45400c412ea801894914480189491840310a7a880654e4512006216d612006122461200621c3612006206961200621236
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 24) (nx := s17_x_5) (rdH 6 3 5 549 0 0 0x980065864c3465800c4c1930cb4c18098b4c8658265869865874e9873e580c130c9e9831f118b4c411932c0271812e980c8000001099b0980c000009b604c34b0d4c06c2f860b4196013068e1b298161a618b4c32606d5c184d06580265869865836580c13067e1b04465a6464cb09836980c104db00000980019b964c3261a32c01a4c0a003265a71960c9805e18ba6181d3032600613018130d1960034c30829530c002680e0d1306c99b43261801341a4c) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6 : 14 = s17_d_6.length := by decide +kernel
def s17_d_7 : List (List Nat) := rdLv WT 10 1 0x2400c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 14) (nx := s17_x_6) (rdH 6 3 4 46 0 0 0x45351a9b68a9b1b6a65b40094db4d) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
set_option maxHeartbeats 0 in
theorem s17_n_7 : 1 = s17_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 9840359621818055408
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1114129,3,[2,4],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (33686018,3,[3,4],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(1114129,3,[2,4],false),(33686018,3,[3,4],false),(4278255360,4,[0,1,2,4],false),(858993459,6,[0,2,3,4],false),(3435973836,6,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,2,3)]),(4,[]),(4,[(1,1,2)]),(4,[(1,1,2),(0,0,4)]),(4,[(1,1,2),(1,1,3)]),(4,[(1,1,3)]),(4,[(1,1,3),(1,1,2)]),(4,[(1,2,3)]),(4,[(2,2,1)]),(4,[(2,3,1)]),(4,[(2,3,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,16,17,18,19,23,27,31],[0,1,2,3,8,10,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 15 15 32767 17 15 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_d_3 : List (List Nat) := rdLv WT 10 1 0x968d9319b4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 15 4 1 0 0 0 0x0) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 1 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := rdLv WT 10 5 0x12d11262267525a2246c988a21b20319b525a21126336a4b46ca0c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (rdH 15 4 1 5 0 0 0x771) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 5 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := rdLv WT 10 10 0x48a66031184801890dd8968906210561089018899d842246c80c4625a2112622884480c66d448018899d84365003118968844a0c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 5) (nx := s18_x_4) (rdH 15 4 3 61 0 0 0x313270616cdf160d9970b035862e18ba607859345a06ec1930b00c2c1ab16383562) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 10 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := rdLv WT 10 7 0x120062498578900311848018841589689003118403108da884480c451089400c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 10) (nx := s18_x_5) (rdH 15 4 4 265 0 0 0x3130327cc00c262c9a2c000c260644c58326ac98035b462c980063f05eb0160c4c19f800593064c1bf204e1c5ab9602d2c00178c000000062c000c934216036605998000100016493064c182d00c0b660d5930002c000) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxHeartbeats 0 in
theorem s18_n_6 : 7 = s18_d_6.length := by decide +kernel
def s18_d_7 : List (List Nat) := rdLv WT 10 1 0x2400c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 7) (nx := s18_x_6) (rdH 15 4 3 46 0 0 0x9069168316a0d583601805831600c160cac36) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
set_option maxHeartbeats 0 in
theorem s18_n_7 : 1 = s18_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 180920798691902082
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (170,3,[1,2],true) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (11141120,3,[1,2],true) := mkSlice (w := 17) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (43520,3,[1,2],true) := mkSlice (w := 9) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (65535,6,[1,2,0,3],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
def s19_Z : List SliceD := [(170,3,[1,2],true),(3233857728,3,[0,3,4],false),(11141120,3,[1,2],true),(43520,3,[1,2],true),(65535,6,[1,2,0,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,0,1)]),(4,[(0,0,1),(1,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(2,1,0)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,7,9,14,15,17,23,25],[0,2,3,4,5,6,8,10,11,12,13,16,18,19,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 16777215 8 24 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_d_3 : List (List Nat) := rdLv WT 10 4 0x1982a6540193aae34418f08374400cc9914
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (rdH 10 4 1 2 0 0 0x1b) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3 : 4 = s19_d_3.length := by decide +kernel
def s19_d_4 : List (List Nat) := rdLv WT 10 10 0x18b29132a88062cac15405f4c45c6a2017d32755400c78453aa2c031e15400c66453aa2c0319954181122414ea24091234b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (rdH 10 4 2 8 0 0 0x3e6e6d5) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4 : 10 = s19_d_4.length := by decide +kernel
def s19_d_5 : List (List Nat) := rdLv WT 10 27 0x801a7591406203f04aa2018b2914403117ea80c407e25d50016e62280c429e095406214f12ea2017d3114403113daa006202314ec2400c7854480188785900310b68a7612006332a2400c4332c8302031053b0900311a5b2006122414ec2418112245120c40d25b584830912069612006231761200424608d84800912123612006221d612006233f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 10) (nx := s19_x_4) (rdH 10 4 4 225 0 0 0x160182616098b0d858d805a6c0c1362c18980b01931b01302c1b1604c0b0304c2c986c2c6c2c4c2c4c2c1b16436058189b1300580c9818d8336bc0cda800583367c0cda80059b063cd830e3cd83360d66000b41306058260c0b) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5 : 27 = s19_d_5.length := by decide +kernel
def s19_d_6 : List (List Nat) := rdLv WT 10 15 0x8018829d50031012a8806203f51004c988a8018825d440310a7a880654e45120062023612006216d6120c080c4612006122461200621c36120062069612006212f61200621236
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 27) (nx := s19_x_5) (rdH 10 4 5 693 0 0 0xd80c360343b7aba380000d806360067829c1302c00004c062004c82dc1b02c0000d818801b1300063609806059000000209f04c0b00000409830132041b02c000040d8301b130184c0302c04019b0000003658000b1f0316131603161b014580c2d860002cdc0c584c580c586c0516030b5d8313164c0c5831b166c0c0001f8583160d55800858313164c0c5831b166c0c02f162e0c581c130160600b00c0b0184c58061b002c18b0260d826365062c0c58000d01c2c0c1613016060b030b030b0184c58061b00b018b098d8260d80d45818b000342d030b) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6 : 15 = s19_d_6.length := by decide +kernel
def s19_d_7 : List (List Nat) := rdLv WT 10 1 0x2400c45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 15) (nx := s19_x_6) (rdH 10 4 4 50 0 0 0x102230346d06446068da5500249) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7 : 1 = s19_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def stop_T : Nat := 6192467149693399088
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,26,27),(1,4,6),(2,0,4),(3,18,26),(4,4,20),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3435921408,3,[2,3,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689292519746568192,3,[2,3,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1224997790627664128,3,[5,2,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (5242960,3,[1,4],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3458817291183992832,3,[0,4,5],true) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757170078986272768,3,[2,3,0],false) := mkSlice (w := 50) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914689804861440,4,[4,2,3,1],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,3,1,4],true) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9570295239278626,4,[2,4,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5764695485306654720,4,[1,5,4],true) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (45036683478958240,4,[1,5,4],true) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2694881440,4,[3,1,4],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1426085120,4,[1,4,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11141290,4,[2,1,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (13511005043687472,4,[0,4,5],true) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4026593280,4,[0,1,4],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3674993371882992384,5,[2,5,4,0],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,4,3,0],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1431655765,6,[1,4,2,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,5,4],true) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17294086455919964160,6,[0,1,5,4],true) := mkSlice (w := 12) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,2,1,3,0],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,4,3,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,3,1,5,4],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294967295,8,[2,1,4,3,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
def stop_Z : List SliceD := [(3435921408,3,[2,3,0],false),(3689292519746568192,3,[2,3,0],false),(1224997790627664128,3,[5,2,4],false),(5242960,3,[1,4],true),(3458817291183992832,3,[0,4,5],true),(14757170078986272768,3,[2,3,0],false),(6148914689804861440,4,[4,2,3,1],false),(17361641477096079360,4,[0,3,1,4],true),(2314885530818453536,4,[3,4,5],true),(9570295239278626,4,[2,4,5],false),(5764695485306654720,4,[1,5,4],true),(45036683478958240,4,[1,5,4],true),(2694881440,4,[3,1,4],true),(1426085120,4,[1,4,2],false),(11141290,4,[2,1,4],false),(13511005043687472,4,[0,4,5],true),(4026593280,4,[0,1,4],true),(3674993371882992384,5,[2,5,4,0],false),(3689348813882916864,5,[2,4,3,0],false),(1431655765,6,[1,4,2,3],false),(67555025218437360,6,[0,1,5,4],true),(17294086455919964160,6,[0,1,5,4],true),(18446744069414584320,7,[4,2,1,3,0],false),(3689348814741910323,8,[2,5,4,3,0],false),(17361641481138401520,8,[0,3,1,5,4],true),(4294967295,8,[2,1,4,3,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(0,0,1)]),(8,[(0,0,2)]),(8,[(2,1,0)]),(8,[(2,2,0)]),(9,[]),(9,[(0,0,1)]),(9,[(0,0,2)]),(9,[(2,0,1)]),(10,[]),(10,[(1,0,1)]),(10,[(2,2,1)]),(11,[]),(11,[(1,0,1)]),(12,[]),(12,[(2,2,0)]),(13,[]),(14,[]),(15,[]),(15,[(0,0,2)]),(15,[(1,0,1)]),(15,[(2,0,1)]),(16,[]),(16,[(2,1,0)]),(16,[(2,2,0)]),(17,[]),(17,[(2,0,2)]),(17,[(2,1,3)]),(18,[]),(19,[]),(19,[(0,0,1)]),(19,[(0,0,1),(1,0,1)]),(19,[(1,0,1)]),(19,[(1,0,1),(0,0,1)]),(19,[(2,0,1)]),(19,[(2,1,0)]),(20,[]),(21,[]),(21,[(1,1,2)]),(21,[(1,1,2),(1,1,3)]),(21,[(1,1,2),(2,4,0)]),(21,[(1,1,3)]),(21,[(1,1,3),(1,1,2)]),(21,[(2,3,1)]),(22,[]),(22,[(0,0,1)]),(22,[(0,0,1),(0,0,3)]),(22,[(0,0,3)]),(22,[(0,0,3),(0,0,1)]),(22,[(0,0,3),(1,1,5)]),(22,[(0,0,3),(2,0,3)]),(22,[(0,0,3),(2,1,5)]),(22,[(0,1,3)]),(22,[(1,0,2)]),(22,[(1,2,4)]),(22,[(1,3,4)]),(22,[(2,0,3)]),(22,[(2,0,3),(0,0,3)]),(22,[(2,0,3),(1,4,5)]),(22,[(2,0,3),(2,0,4)]),(22,[(2,0,3),(2,4,5)]),(22,[(2,0,4)]),(22,[(2,0,4),(2,0,3)]),(22,[(2,1,2)]),(22,[(2,1,3)]),(22,[(2,1,3),(2,1,2)]),(22,[(2,1,4)]),(22,[(2,3,4)]),(22,[(2,3,4),(1,2,4)]),(23,[]),(23,[(0,0,1)]),(23,[(0,0,1),(0,1,2)]),(23,[(0,0,1),(2,2,3)]),(23,[(0,0,2)]),(23,[(0,0,2),(0,1,2)]),(23,[(0,0,2),(0,1,4)]),(23,[(0,0,2),(2,1,2)]),(23,[(0,0,2),(2,2,3)]),(23,[(0,1,2)]),(23,[(0,1,2),(0,0,1)]),(23,[(0,1,2),(0,0,2)]),(23,[(0,1,2),(0,1,4)]),(23,[(0,1,3)]),(23,[(0,1,4)]),(23,[(0,1,4),(0,0,2)]),(23,[(0,1,4),(0,1,2)]),(23,[(0,1,4),(0,2,3)]),(23,[(0,1,4),(2,0,5)]),(23,[(0,1,4),(2,2,3)]),(23,[(0,1,4),(2,2,5)]),(23,[(0,2,3)]),(23,[(0,2,3),(0,1,4)]),(23,[(0,2,4)]),(23,[(2,0,2)]),(23,[(2,1,2)]),(23,[(2,1,2),(0,0,2)]),(23,[(2,1,3)]),(23,[(2,1,3),(0,0,2)]),(23,[(2,1,4)]),(23,[(2,1,4),(2,2,3)]),(23,[(2,2,3)]),(23,[(2,2,3),(0,0,1)]),(23,[(2,2,3),(0,0,2)]),(23,[(2,2,3),(0,1,4)]),(23,[(2,2,3),(2,1,4)]),(23,[(2,4,2)]),(24,[]),(24,[(1,2,3)]),(24,[(1,2,3),(0,0,5)]),(24,[(1,2,3),(0,4,5)]),(24,[(1,2,3),(1,2,4)]),(24,[(1,2,3),(2,5,4)]),(24,[(1,2,4)]),(24,[(1,2,4),(1,2,3)]),(24,[(1,2,4),(2,4,2)]),(24,[(1,3,4)]),(24,[(2,3,2)]),(24,[(2,4,2)]),(24,[(2,4,2),(1,2,4)]),(24,[(2,4,3)]),(25,[]),(25,[(0,0,1)]),(25,[(0,0,1),(0,1,2)]),(25,[(0,0,2)]),(25,[(0,0,2),(0,1,2)]),(25,[(0,0,2),(2,1,2)]),(25,[(0,1,2)]),(25,[(0,1,2),(0,0,1)]),(25,[(0,1,2),(0,0,2)]),(25,[(0,1,2),(1,1,2)]),(25,[(0,2,3)]),(25,[(1,1,2)]),(25,[(1,1,2),(0,1,2)]),(25,[(2,0,1)]),(25,[(2,0,2)]),(25,[(2,1,2)]),(25,[(2,1,2),(0,0,2)]),(25,[(2,1,3),(2,2,4)]),(25,[(2,1,4)]),(25,[(2,2,1)]),(25,[(2,2,1),(0,0,1)]),(25,[(2,2,1),(2,3,4)]),(25,[(2,2,3)]),(25,[(2,2,3),(2,1,4)]),(25,[(2,2,3),(2,2,4)]),(25,[(2,2,4)]),(25,[(2,3,4)]),(25,[(2,3,4),(0,1,2)]),(25,[(2,3,4),(1,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,12,13,22,23,26,30,36,44,52,53,54,55,56,58,60,62],[0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,24,25,27,28,29,31,32,33,34,35,37,38,39,40,41,42,43,45,46,47,48,49,50,51,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 157 157 70368744177663 18 46 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_d_2 : List (List Nat) := rdLv WT 10 5 0x404f8e93822913a702c61b4e034c7c9c1138373
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (rdH 157 8 1 0 0 0 0x0) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxHeartbeats 0 in
theorem stop_n_2 : 5 = stop_d_2.length := by decide +kernel
def stop_d_3 : List (List Nat) := rdLv WT 10 40 0x2b33ae10d3c2dc82cd3c01a22cd20613e12d2066d62752061a60dd2044e23a521e20e945406a8e948026988f48093a0e9482c712744850238e948093007748093009f482283a520094223d20045223d2015408a521411e2752032e823d20802294803b016348501386d4508b186d485243e5202b4034d1421a63e5216022748504683745091383748028c7d20f341446406a8e945099584b422e013e10d08aa281151420c2c051456c258754502d047f4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 5) (nx := stop_x_2) (rdH 157 8 3 16 0 0 0x279d7d5d74f3d1c740d8c3) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3 : 40 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := rdLv WT 10 64 0x320052a23d590036d11eac8104789d5640659047ab20404e1b55902487cab042b40215590208d06eb04034495608d1141ac10b040458201a44aaa12c5204b5508168195a88027c1184355089382341aaa1061046435440cc51823086a206649c11843517819861046a2f0330ee08d54b1416e08aa05a2df045102b0460e4a8ae015823072901b28a0235111545011ac102df14582306968ac10610464354dca09c08aaa4a282045581b941022aa88aa0811560806a8b04501f8455808945022a88dca28115543651408ab04014fd1584550408aae1ea006b25407040026aba000f345508142b2aa1003995957403d828aa10292b612d440b400a59caa81680149dd550814975096aa1788c0554203990c2aaf001495d517800a442aa81690258755512b05a40eaaa05a02b61d55556416808aa05a021645508d7801aaa840a42684b517800a490aa81680148675
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 27 0 0 0x2f50498130061cc3e0f87c3e83c06c04c2e83d461813) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := rdLv WT 10 64 0x1d01b68a2c0568292550a921f2ae8003bc954215a00eeae80069c954215a01a6ae820034d61605046aa85602275742d406eaa15046837574032da8aa1065a08d57411406eae8065451600d5023ac02a8354580354062b009e0d51600d524b0b035458211d828b006a809d600ec1aa2c100a5745820fa828b03fe80515c45500a2ba08028b580281fc23ac02a8281fd600a07f062b009e0a07f580281fe4b0b0281fd60805148a890053a1fd600a07f04eb00760a07f58200ea68a80e08013158235417eb04003f8bf582014502ae800f4d15420518faba06d4145509e6828b043b305160835baa2c049809458009411eae0506784758200a868b0423b0116083ee0a2c11a20bf5640499074ab20b1c499159020471d2ac80930109564049806aab20820e95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 27 6 0 0x3b9bd339bd4ae5f49e57507c00c8e8fd0360dd) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := rdLv WT 10 64 0x5101386de2aa0404e1b5542f120da8a517801855d0f0030aba1e00775508499074aa8921f3c5540921f2aa17883e55c010b2e2ba1e0035570bc010aaa10ad00855740027e4ae87801055c2f004fab90010bc55080a5447aba040720dd54411a0df8aa81046837574032901caa9c20ca87d5de0101cac049801991600066411eb04034d7561e0688b006880e5608069afac06483445803441f6ae002b07211d41a0560c78a206815839510340ac7dab8180560e56024c144809305023aba000ee11d5d0009f08eb040930515d04004fac01411e900aa0a08f57402ad04eaba032c2ad15c1541408eb0402823d5d04504eaba032d1458200ae68ae0aa00b74582014426ae801108275740058c13aba08016357401dd036aba036c1dd1600ec1404eaa103b01635741140daaa1501386d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 36 15 0 0x871dc1acae2ad767aaaa74faa88f47a1d0e8f4fe875) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := rdLv WT 10 64 0x200b40613eb00aa0336b581a810c4eac0659a810d61601869ac0d490375508c34c1ba91541a809560806151ac100a2875820141429ac10071f458205bd029ac100717450147a0cf92c006a31d5156d01a8a236a0329d583cb01a8a2400d4a9d58200a8c29ac10035214d4035c298cf92c118273458229d828ac8186a84b5117f306121abe01830c7751780acc30ab8458042f16024c044e2aa809320e955416389322aa0408e3a561e126022ba1e01095540498084aba1e00d5554049806aaaa0820e9583b901047aaa0052a23d550036d11eb00101c88f574080e44eaaa0411e2755d01964072aa80cb208f57410098eae100d19535708027c21aba03240a255d01920442ae019704fc5758d007304eae80c9007357086480cbaba0034609d5d01920156ae10c901a35720065f8ae820068d5d020fb0daae80db20fb5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 29 30 0 0x63ec5e2e87c01c3d77b9dbf077fad76bacf63afd7ea9d3e06b) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := rdLv WT 10 64 0x14205a41d2aa157305a45508168d1096aa112b05a34554205a68425aa844ac169a15509eb9025a89e898812d542256f248a60560c425f1606a031096a13cc4097c54181584be2c106a04b5104f35025aa842dc51843550812a421aa84014623d542037d146aa039b2ba10d54214673421a80c27ceb84351ee0309f086a202b313e10d44028a27c21a8bc2ddd2914dd8bc00c2aa1785b861550bc08f2be018309d7550bd35430a9bb17801dd542f0b70eeaa178129d7c030852baa3dfc030855178c214e9aabc62ba74d45e02b110aaaf015895d5508c184e9aa85e0c2735542f07739aa201842955517803fc42a8819a3131275178198b7228bc074a4517800cc68a8819983090d51781993922f80416625d542dc82ce4aa00d116725124701a67aa816e1d091540b418342aa05b827245502d06068a880610a0e54c0ac1c95104aa144180560e5606a047096b005a030775
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 20 37 0 0x4fd9b8098c302611b02646e6f2f9bcbd527) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := rdLv WT 10 4 0x878c4096aa8186a84b550816ccb096aa1093204b5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 40) (nx := stop_x_3) (rdH 157 8 6 1 40 0 0x127) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1 ++ stop_d_4_2 ++ stop_d_4_3 ++ stop_d_4_4 ++ stop_d_4_5)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) stop_l_4_2) stop_l_4_3) stop_l_4_4) stop_l_4_5)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 324 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := rdLv WT 10 64 0xa120149025b2840a164086ca100148a3086ca1780e648ca17800a430b285e00290eeca178043c8ca1001488593285e002906aca17800a420b284021e1055420101cc17650800a5a7839617800cc1491940b4180524650914dc046502d0103aaa90020b30eaca100859018b284021649328480121db28480525232846cc042c8ca19a20141062ca11af01154235e0249943344006b2650804606aa120888e5232840b403948ca17803948ca1008782b9328400524ce4c24006b8e1550900217465001485392a900c0290a6ca120039429b284804c30a6ca10014b33062ca1008782f9328480137546ca120042c1eb284803315100148b5062a24001982916aca12003945ab2840b400a426b285e002909aca1008784d55090005275d94240014b29650900052a6594205a00521bd942f001486f612000a490f1942002924326509002421d594200290ce0c594240033875650900052a5d94240014a8f650800a433c9942401a98676
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 155 0 0 0xb81ac82fa04f46186b027a0c302616c0986b0261ac0980d604d40190262027080301b000300f80f86b036800189304600c3580180860030130030004c358218000302600c05803010260618130b60261ac0986b004c0d801c03c02686b02646c09a0d60264cc04c1ac0986b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := rdLv WT 10 64 0x29c0206793284031237b284031238b29c201191b29c201190b29c2010c9b3a080502fb2848007f0bece82008ac8ca120048caca100cdd48ca11113079232840337123284031192b2840336f2308060f3412ac2800c1e68ca100d43aacc100cdd48ca100438792328400f240e2ca100c450acc100cdbc8cc11113079233040337123304031192b29c00f24e329d000792329c2010eab29c20079a331d00079232840215955304021596608060e656594e100856594201a831d942019b9919420188c6d982019b9919820188c6d94e100831d942039120c765080606a31d9420f6444c46107b01a82558500f603519420f6010e465083d8081c59820f6444c465383d809c653a01ec04653841ec14663a01ec046608d780c0d5942402939194205a0a4812d9422560b4149194205a02419650816801495b6508168014b4d650814901884b650800a4ee831650816801494165081680149756
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 60 13 0 0x6b19606b0a708f0030a705380da13e1ad01b097206b08f04781b41ac07c11c21c0fc03601681b81301606c83b8378130770365013) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := rdLv WT 10 64 0x5090053e4664044a081159904101f84565091f808aa1200cb55424028cb594201d9062aa100ecc954240262aa8481023b48ca120888ed23284804d723284804d9232840b403b48ca17803b48c240076d04ab0a0800eda34100d108cb29c22c0405eca7780405eca70080bc23b29c006a0be4ce8201405eca70280be4ce82004dc8ca7009b924ca1009d8359314d12410114a6880484aa202a93035930f5100c50576b0f5100c50418b0f5100c0d64ce1ea024954e202024994e092006b26102d01882d58403105a839650902dc82d5942400688b565090045a2d59d040082d59c20105a831612019905a82365091a211d6508c409a12d87bc100304d650906249d674100a04d6741003ce467410033a1359d049a80119d0142805185e018848594e4008a659c801090f19420108f83165080423f265080423e09d940b40620676538040ce0c594e010338276539002297653900228f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 142 21 0 0x40006023003023000018558021811800c118006046000c0460006021800c3580306b000c18c0030d630c06c00601b0030361ac6180d85b80182d80060d600616e21ac09800c04c01809803013005c2bc2bc80300f001c3593b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := rdLv WT 10 64 0x3840228d062ca12344432cc1b283110bb306ca081c411b284816e2048ca102d2023096ca12c505a023284404610d06b284014608c21b284024e08c21b285e202321aca178018411b285e0077046ca110118392a2c2066404610d45e0664046a209e0cc2d9011b2816e0808d5582023072b0460808c35b2ad820230d6ca1205b9035b2ad80b64046c2405b20230d6ca1205b85b230800ac118395103305608e4a2b03305608d44806616c15823655b00ac11ac100c5011b0a022514046d0462808d556c5011a8a08a02307ed0402814c11b2918a053046c2400d2d04ab0a0801a5a328480666968ca12306968d046094046ca460814c11b32036504046cc111541011b305e202321acc178018411b305e0077046ccb60808c35b2844a09c08ad0400199022b2a02250408ad0403320455104f066408aaab608115548203fe04565410407e1158480660ac22aa8480560fc22b4100a04555091407e1159421128a04565090053f4682004a0456
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 234 24 0 0x1d8cf81315751a618703602c5dc758498b7a38d17f02602c59d1262be06cc18c314701b0f6000c06d4018d3000c42d400634c00310b0913f0061cc00634c06c0031a609f80315600b0060ab465800618300616c0181ec00612c0184340180e612c06c00612c0184b286f8018430423e00c03600c03600c6d80d87380184308f803206c218018130bf11740d82b550df0001834c00030d30031a600c69839c000e70df0400c31d55036) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := rdLv WT 10 64 0x18e8001ac998e10042c994c10ad0035663a000832663a0800416642c0208d663a16203765304411a0dd98e8065b1194c1065208d663a019504663a08203766401a204766402a834468201a2189682005ff4468201a226960af040344650900d12566401a2031664027834466401a249990b034468201a220f64b3040344664100d02b66081a0560c59904035468201a219d65091a2283650900231965090b0404650900d22568201a220b613704034466401a202766401d8344660880841386d6608808643e598215a006a085982202111a0dd9820ca40422359421160206365081680818d942f00818d94201031847650800d431c99420110dc9850402818d942050318316508140c726509e080818d942411120636508c180818d94200730c609d84805031895674100a0636508140c609d94201031a6f61370400818d840307304e97d94277e02027650cd10039827674100228d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 30 52 0 0x39e8e38e3a32c018dfa36e35ea34e81ac00606c0180d80318652c358c3) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := rdLv WT 10 64 0x7402a8094674100a0cf674004a02767401d8094674004a499d0b009468201a251942423b0119c2050158276708140572670900a29b670900a0e16741044c14650907dc146520040ffc654100207f6508040fe0c594209e0207f6508040ff2650ac0207f6509000561fd9424008a459420103f82765081d8081fd94e01029c99d040082fd94246882fd9424008a05990126022b2024c0408ecc740042423b31d000d508ecc82049808cc741001aacc800823d5900aa0208f663a0154827598e80cb0aa466382a80811d990400823d98e820827598e80cb4119904015c9198e0aa00b646641002213664107d4046640ffa00466388aa004663a08017366380419e11d990401509199041f701198e8003982766384032e09d98e80055827663a0800ab663a00ec81b598e80db0764663a036d0466401d80809d98e82081b594c1101386d664056809265304490f96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 79 58 0 0x12400c35800c8dc91d01ac06c0191fa52c0181b11b801a10c00601600d405900621720f5401600c0580180b500602c7bc79d40bf0031df1df1df43ae86b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := rdLv WT 10 64 0xa1581411aca70ad406eca70832da8ce822c0a329d60524ca7091406eca70832a28ce82014392ca40354e34100d5155040354614100d5194206a80c594209e0d5194206a92650ac0d51942423b05184806a82558528900d519d04035465081aa02765081d8354674100a105674100c5194eb0314674100a11b650907d414674100a03f674044a0146708dca0146508ffa01465386ca014653848028b67410013346520140ffc6820140feaa820140fec2820140feca10281fc18b28413c140feca10281fe4ca158140feca12014522c240281fc4ab3a080503fb2840a07f04eca103b0503fb203820145509007534674100a0536538140a72674100a1316520312004c59d049e80519d040282fd94246a82fd9424003f8bf650900a2816538403d34653846d414674106b41465090ecc14650906b754674004a0476
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 170 76 0 0x9d39cba529c79c3881b41de1dea015793794f9a79b79b39af9ab801a81b521de1de68e67e5200c0d8cbc8738c9c0198f86f98b93b18f86ba219e06d296a00654e52c2df29f0bfcbdcbbcb9c001a40da00c903652d03659e58e00d18681b0057e00c9d80195b93b40181b0061acadc0da55e54e00ca7ca5ca1d0869281b435a27726f52571) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := rdLv WT 10 64 0x29500d138ca11830688ca103442a6ca068809f8ca8034404eca10c90688ca0760d138ca803b0688ca103441f6ce82004422cab68809554e05a0c1194e06080e58528900206b674100206b653ac0206b653ac00b64650900221365384051209d94e1019b8276538480337670800ac7daa9c200619329c201339329c240099b38400560e55c2003305609d9c207600660ad9c200330572670ac00660ad94806815f195040340ad942068158316508278340ad94206815c9942b0340ad9420681582765081d8340ad94eb0300ad9d005023aba0805023b3a0154145741015414674100a1c76741000b7467401404eaa708088413b29c2016304ece8201404eca709002c6ce803b05154e103ba06d6538436c1dd19d0403b0519420760a027653848a06d6538436d1467401492a842b4149329c200779329c200d3933a080524ca709001a6ce858145
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 195 120 0 0x34750740da7f99fa9be000c34c00c6980181b26b800606c0069be0d6139c01a6b8196400612c2d89de1dea5037f30f12b9200d1fd51fd2768923f8ddc8aea60e5529068e59e20f801a23a1f9186a0ba0f93b437186a0b841f067e85e84e58e00ca03941f40f3ff501d281b41af9778030d61fb8019f39eba9ef9e79461a93b3c703683bf06ae75e73e5ce) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := rdLv WT 10 64 0x1420101c88d653856021f653ac406fc653a1620376538440720dd942208d06eaa70882341bb29c196c4e329d00cb62329c20ca4072ca1065208d55384194823594e0ca827194e806541194e15801cd94ef580465385600356741002039653804073265390406fc653a0820376538440620dd94e110138376538449037674000cc811d9d00aa00664670800cc854d9c200332043674000cc809d9c21920066467401d8019919d000332499c2f0019919d0b0019919439c1a2719422c1a271950068811d9500aa0d11a080688b6da080033d11a080689c650344063c65401a203165081683446504f0689c654027834465081a204365034497195006892650bc0d119560689c6542c0d1194206880e5a080688845955ed00d1194240352dd96bc100d119424034d7d96b89003e6468201a22d96557d4034465581403446509044744650900d35b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 101 161 0 0x1ac0d86b01354755f5675573af03686b036a1ace9c0d889806b54f39f03686b00461ace5c08c0d80234e1c0999353f02664c9c781aca0018d300303600634c018f31bfa8fa8b8ddd2779b780336735f51f479a8b8d5d273943d0ef) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := rdLv WT 10 64 0xa703b206de329d007640daca70883ec36b29c36c1d938ca7406d83b2329c21b641f6ca70db4138ca7406da08ca07602027e32a00ec0404eca7081d8039b3a080107db29c8206de329d041036b29c220310daca1101386d55384404e1b594e010aac98528bc022ba1e011542f55701194ef05501194e178018594e17801dd9d0f0092650849808aa15a024b8ca80ad0124ca11243e5542f0ad01194e11243e594e003597194e8001ac994e10042c994200354372653800d433c994e17800d594215a006aaa70856801ab29c00832e329d000419329c2009f9329c2f0020b29c2004106aca708920dace879002329c80035e329d04001ab29c209e006aca7081d801ab29c240042b29c80041e329d040020b29c24004fb29c616c02329d60081230a510080e55d00101caa840203985aca70080e423b3a160101cb2840208f55580411bc6542c0208d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 178 173 0 0x5ff60f5f742f03686b303a1381b4359ffaffafba0f9935ff5f740f036a1ad01c0d889806b0f35e718600351f5df5d718686b186a7ea1ad5fc8c359f3e75a7587000d2f6006b8eb7e7ee51f7835adb9130d622603581a630c8f7c2d79f3ad3ab3eb2e0359230c27be06b01f326b1eb0e30d57f0d630d201acaee4ecc9a94e30d29c3580300d8006a2e32c0d86b4f753f56754f0030d3000d0d6abe5573bf) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := rdLv WT 10 64 0x1504015c9194e0aa00b646541002213674114d404654107d4046740dca0046540ffa00465388aa004653a080173653a08019b65380419e11d9504015091950400923d9d043b101195043af01194e453d01194e83ad01194e83c50119d0454901195041f70119d040040919d0452f01194e1183226d653855d4c19194e11018a6d653840b4812d94e112b05a465384406212d942012488316538043ba0c594e12089b594e120812d94e101a89536538409a254d94e104f035165384014610d94e100938436538413c028d9d0192022a9c21920512ca708648110b3a03240404eca70039827e329d0007304eca708065c13b28400e647c13b29c00e619c13b29cfa401cc13b29c219200e6ca70055827e329d000ab04eca708068c13b29c21920156ca70802ac39b3a0325002329c80073e329d040039b29c209e00e6ca7090032eca72002af8ca74100156ca70900346ce80083ed5d0076020fb6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 88 194 0 0x8be45744f00665e1fe3270f731f49d92b9278a584ec47e00611303644d10d600350766765f2627036b1fa23b23b17b2ba23b23ac7e0d6958dd8bc61ac4e196906b30f93b585c0da1ac0d84ff60f607) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := rdLv WT 10 64 0x6080610a1859820182095565090010e105942400208716608c29880dd9820ca614c46509021c80dd9424103883766189206fc6640c49037660bc6203766251418809598455062025661880e4a88256608fd80cc9d84847a0206b665828802d9198241113041665828e05c9198201a49827663803fc338276608c45e21b598e00ff0cf2660856807f83566384194c87d84801890e59483ea02719c6e500271947fd0027194e400b9f194e400cdf194e4a280119c8762027194875e027194e75a027194e78a027194e40090c59483ee027194e116032bc65384580f2f194e400caf194e400f2f194e11639c0465387380409194e116033e4614a240040919d0f00811d950126022aa024c0408eca740042423b29d000d508eca82049808ca74100212ca741001aace80550101cb2a00208f55402a80823d94e8055209d653a032c2a9194e0aa02047654100208f653a08209d653a032d04674114b4046
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 75 208 0 0x3581b05f835aa3887883aaee4bf6ef6e76d7114dd44cf0064cea63adbed9e97ea96eaa5793b4a76a769f68f0a5e24f897d2ad2ed0e92ea91ea90e8fe8ee8de8ce) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := rdLv WT 10 64 0x2848038ba3410028f40a6ca0147a05393090028f419ed0401199a8c3de0801898b41183505fb4100305317eca460c14c5fb41003513fb08063d3412ac2800c7a68ca100d463ac236a03504ab0a06d406a3284f2c06a34100c0d7a3284874745509007474612006a68255850400d4d1a0800d70a6aa00d70a725520181ae14d942400d48536120035c298cf6141001ae4c58403506784768215f80d4682018a0df6820288094650900228768211c80c46100d41c32650902dc814d9424011685365090071e46509001a214d94028e40a72682008ccc468230620bf6640c408e12d99005a0310966401680c3559903102189d66406598810d9823102389d660d9418863d840b4c40ba12d982310ad84b660816988d1d9824966204b660bc6209d6178bf988435982f00cd9d8461fc03061617805fcc1859820183090d660808bcc18585e0183085d660bc012218585e01a66861660bc01221dd9820181a9556
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 117 227 0 0x200c0d9e3d01600656e10c00c2180194b81b78755dbc3594381b4358018430001813006004d0067570860757400302600dd3c09801801300610d02642183315b81b257050018013000c2180373743581b0d6e5ebcee5e88b81b5) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := rdLv WT 10 64 0xb033302b04aa0c18158395103060560e59560a20c02b6802d01a811d8500183b84761400613e11d850400c27da015406a04361402a9a8275850196154d46105501a811d85041a8275850196835184154016cd468215e80d4680d9400d461115400d4614100328b6141003e74614a24002dd1a08a8a03518500183bc985001869c98480186989561410030d365082780c34d850b1a80dd8500cb63518500ca8351a1601a92650ac030d36120d406e25585041a80dd942350188376508d490376808941a8095a0801952d1a00c1a811da015418351852c100c51a0806048d1a0806285bda0835b8351a08062825da00c1a92685818351a080a20a2a84805143b41014418a32ac14418a34108e406a34106a03f04ad001a814c23b402a80d40a6d040048d029b4100a3410a6d0402814c4bb4006a0539342c035029b201400d40a6c0350298cf93410035149b410028f45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 192 243 0 0xab016006055800313f156039c0b85581b0e600c39a6b803016401a30c0180b00700effe97e52dc61a0d694e30dfbdf9c0d80b003548f290e06d1fc0181b0d68de46703645700181b00626ef8e63e12f31701b000cf9c7ae30df7df7cf1c0d8137d73af1cf8e1cfae06c00df7d7cf7d738f036a86f800303600606c00c06c1de24e09399ba00606c0077bdb90018738c30006aebe5d7c9d81b000374f78f0360003797276) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := rdLv WT 10 64 0xdd8804072aa10b72039550803441caa84020394e2ca100c4241cb28403420e554230a620376140c40720dd9420ca614c46140329880e5942b00c21585e01880e59420181a83965189206fc6540c49037650bc62037610334626204361001994520436100199851843610019989384361781998843585e00332097617800ccc18585e00333077617800cc837d85e01882cd94020b39097650902dc82cd942400688b3650904e482cd95625000b646502d310258256508c45ee12d94248e0347b65092380d29594620392a20959423f6033276508fd80d28d948fc0404aaa05b831025b28168304322ca2960b41823281683042deca05a0c106fb2816830412ed0f03062340183101cb1bb120040d6ca120034435b284827240d6c2453901035b0bc00b66232848005b1a2ca1202d9392341014400cc8ca05a144182328288304072d0405101035b2ac144040d6cab051005b2308060560e423b080ad4c0ac1cb08060560e4a8b00c0ac1c8255
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 159 259 0 0x6981ac0030d303580183580061a606b00306b00306b82700b0d300d80580d80586b567153c0dc1398353f0d604e09df5c3580303712e00c5dc0d8b7b0ee00e19c0daa8b381315f619c617e15d200c11b03e03604c8d800604600602300644ca14f453d003036001840b84f701600c35a02d03e28e00c02ad00602c398) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := rdLv WT 10 64 0x5080624e835942014524e10d94209e028a28d942f188275942f00d2ad942f00cd9d8dd8bc022a85e772023285e16e4550bc016e4650bc01a2aa17803448ca17808b48c2878060c2ca100c18486b284045e60c2ca17801844bb285e006161aca178024430b0bc0309f0c2ca178018622b285e00618bec2878060eeca17801dc4bb285e00910eec2f00c1dc42b2bc030772baca1efe0183bb285e30773a6ca17aa0983bb285e0077626ca1780ac43bb284030770c2caf00c42baca178c43a6ca17801846fb285e00771beca17804e48ca1788735542f00f6861650bc03da1dd942f028691942f005d861650bc01761dd9420181a9556100c2165c65080610a185942017706b2650803fc42c994200ff0cf26143c0303561780610aa2f00c0d442b285e00ff06ac2f00c410aca100c104aab0a00309f930a1e01820b0bc0309f550bc03e21059420182088561200610bc65090444c1058480184f8956
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 173 275 0 0xc381b43591b02688700392f90702632c0dc8f801809849278ff447c43801809887f00391f8f75df5e787717f03604d196a30c8d8135c7c38f82f830d446bae30c8da50368ef8e78df30646e33d0d71af18eac5f983236a8bf0d60ae86191b86f00b01308b78af0163cc861a23602646e29d6bd0261ad13e04c0dad38c3236b3e30c60c8d8c3227d23609eb1e30c35ac38c306b026afe30c24c0009abb86b) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := rdLv WT 10 64 0xa102d204b82aca102d204b12eca112b05a412eca109305a0232840b45b9154205a016e46508168068aa840b403448ca102d204b322ca112b05a4322ca102d03a1232840b4068554205a034246508168290919422960b4812d94225652c169194205a02481650816891204b6509eb82d01194205a045a46508c42b612d94205a62347613d105a03119424966204b6102d0188ce594205a6246d650816906f84b65089582d20df6509e482d01194205a02724651880c425f19503101884b6508c0ac1884b6508d406212d94220310969ad942296406212d940b40621dd6508c5d4812d94831025f1950418812d94209e6204b65090605612d94241a812d9421866204b6509040969ad9422968204b65085b9021aa8401a210d5420104784365080df4810d9420123084365080695a10d94221cd086aa102709021b284014610c4bb284012228c21b280614657421b2840146c4c21b284073628c21b28403da28c21b284028a28c21b284014637c21b080613e10d542023131276
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 164 296 0 0x273da079ef9ff9f72f73cf3fe993000c04c29ea00602614f000c04d05ea006009cefcebc23801602683f500b0134e7a00c21c0dce380340d83fcdfb06f36f34f35eb31e0ee0df34f33f32ecc7aa0060d300186b001930e1ac00c1a60030d600325fc9774b786b002c3580b069802c95f2acb394cde31e5206b93f897) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := rdLv WT 10 17 0x422c0610bc650902049c918dd890010246509001023459503102384b68781680c46143c0310965401680c425850f00c35595005a030d56800c407210d8503101c89d6540c40862758501966203965406598810d9423102389d6508169025a6b6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 324) (nx := stop_x_4) (rdH 157 8 9 30 322 0 0x717407d0fd0ba04c618038076e718604e01db5c61affe06c01b4f9fbda3c0d9f9c3591319f) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1 ++ stop_d_5_2 ++ stop_d_5_3 ++ stop_d_5_4 ++ stop_d_5_5 ++ stop_d_5_6 ++ stop_d_5_7 ++ stop_d_5_8 ++ stop_d_5_9 ++ stop_d_5_10 ++ stop_d_5_11 ++ stop_d_5_12 ++ stop_d_5_13 ++ stop_d_5_14 ++ stop_d_5_15 ++ stop_d_5_16 ++ stop_d_5_17)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5) stop_l_5_6) stop_l_5_7) stop_l_5_8) stop_l_5_9) stop_l_5_10) stop_l_5_11) stop_l_5_12) stop_l_5_13) stop_l_5_14) stop_l_5_15) stop_l_5_16) stop_l_5_17)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 1105 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := rdLv WT 10 64 0x14236602075650900216465090021640eaea11b300292328668804062ca19a20124ca100855c18b284021579329f0890023284800e5271d4240072904ab89b509001ca4750a0800e523a8401ca4062ca10072924ca120045beca1001482b932848002b0eaca12000a470b284005349328560029a3284806014d1d4240281d59433448051942402855d94240072d194240014853660918202338aec100879817c9d42002905e0c5942002905f265090005e1d594240014937660900216607aec12006662ca1001483d062ca104f002907aca1001483d932856002907aca12000cc1483d750900c02907aea12000f43ab2866890007aca12000f4abb284800e507aca12000a45ab304021e609aca12000a426f1d4282000a426ba84005213418b28400521364ca12001343ab284800293ceca12000a4b0b284800290dfc750a0800290deea1001486f062ca1001486f932848006f0eaca12000a490b30480183387575090005219d9820029306793b048019a98677
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 1176 0 0 0x18013001809814f00310b02600d22ac1400301de00af0055a0060578430000c04c01813001804c02c00c6180060c60060d60060d6001a1ac00c6180060b60060d6001a44358000604c0182300603600c24c358000181300608c0030930d6200c49800006021801810c00c10c00c1ac0d81303602610e5181b02681b02610c0984302606c2181308602606e1d80304301b02600c06302618c00981b201303604c0180b604c2d8102606c0098000c009800184300304302600c16c00e5d800c0b60260018058018835a00182180980306b0860006021800030431001810c00c10c06c02c000604c01813039c0181300300b0018013001801b000c01b00606c01806c0180d81301be000c0980300260200624604c00606c0000c04300650c00c1ac00181b00601b000302600c0d80302606c0980d81300602180d700098200c09840200600d923200628c21817e04c35831800c03180180990b006b0030d680182d800c02d80180990b06b000c41ac00f000c10c0060d610c000c029c218000c10c006010c01806c00c91902bc00a70001813027c0181300181300b00604c01801300601b000c06c00601b00b000604c00604c02c006004c006006c003006c00601b006004b81b02608600030098080308604c00606c0000c10c40194301ac000601b000302600c0d80302606c0980d813001808f02610c0026200c0980034256000d01300301b00300b11604c01dc618131160261ac01303604c0d81303602606e6d81303604c06c04c1ac04c358130d604c0581b204c6980130360260d60261ac0986b10260d3200130d604c3582181308604c21809cdb02610c02610c01303580986b043036026021813036400130d604c0d604c10c0d809808640981b0002602381b02606c40981b26604c00b80d80983581306600bc02606c81301b0130360260d600fc00784098036004c358130d610c01b802700264cc0986b0098ab01310b01340cc101a612b0664358698005c0cc0d83301b0260cc01386b0334007801a62568358130d35000783590b000e1ac81306b40986b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := rdLv WT 10 64 0x14e107b01194c7083d808ec7083d808085d4205a031034ba84031034843750bc031034ba840310348397539002069e3a9d040081a5d4e10081a418ba9c209e02069753840206904eea7081d8081a5d4e10081a64ea70ac02069750807bc80c594201ef2499424008b85982010f304166080606a72e4ec1008598927608d98085988ec11af0188cc11af01892760cd100c0d64ec100c4606ca108b00292328480081052475090023ff65081680149194205a00524062ea10014941062ca10014975062ca12016801491d4200292043650bc00524650bc0052493a840052408eca10087924ca100f8924ca100148359328400521064ca17900052475090021e4650800a480e58504001982923a8400660a4927509000524166ea10830029232900c029271d5040300a48ea10300a480c5d4206014924ea12000a481add424002d82923a848010e2b28480608715d42010188756508278081d594201241d5942b0081d594240019903aba84806081d5d4276e020756
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 790 46 0 0x6d42161ac8581ac42c35821901ac46581b01600c2ac02c0180b00615601600c27602ac0182d8030ab006016c0186b026156000604c00301600604c01804c001813000c058006004c0006004c000c21800608604c0186b02622c0980d78c302622c1ac00982ce0a78027e00186b095c09b813095c35a23036097a024e000622c118000602600c09800c02601600c098000601301003043026000c04c0c7a80bf82022e001a805a18c04c1ac04c20f081c0d809828e24c09833201303640980d830c04c1ac0986b0261ac0981ac8130c6002600c81b013010e02b84302600615600305580181ac00c02c00c486b00301300cb81021e001a8058030261ac04c1cf037e0db800302600180580302600c030c09801893020e02fc08130d604c16c01af013000604c00601300180130360260978932003c204c01b01860260d604c358130d6040986b02616c8004c0180d81308601fc04f0261ac098358618130018498130d604c3580770004c00c2ac00182ac0d600180580d801943581b0060370ec2180302616d05dc01813000302600180980302600300980581b08606c01c2308604c18d0260b603602600c098ab0262ac218130860409802ac21800604c00604d006004c016f00310b00130060ab00306b00306b000315600606b000c098003009802ce00621604c0186b02600060ab06b00306b00306b003013f0d600c5580180ab4018438260ab8030ab0218000c009800c04c018ab00306b026) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := rdLv WT 10 64 0x29c2401bb91d820181799365090030b50beea7090007a17dd42400c48d6ea709003d6475090073e4650900230f66090034b36608021cc1e48e15c40307920597608060f240e2ec100c450ac15d820188a15d420183c938ea100c1e48255c4da840307923a8500183c91d4201887559420183cd19820183c938ec140060f247508060f240b2e15d420183c91d82018875594c100c43aaec100c1e48255cdfb040307923b040307920c57136c100c1e48ea70801e48ca638400f247638400f24042ec100c42b2cc70806215976080620c70b2e15d82018831dc403106385d65080620c765304031063bb0403106382176384031063bb04031063bf77b32c100c418eec100c418f10dd82039131063bb040303518ecc154b01863b3041ec021cc470ae20f603102cbb041ec06207175083d80c4e3a841ec0620957136a107b0188ea1403d80c475083d80d466083d80c4e3b0500f60311d420f603102cb8575083d80c476083d80c412ae6fd820f60311d820f6031062b89b6083d80c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 347 79 0 0x432161ac06c1ac006c4981b00610c0181b02606c10c8586b000018130060360001806c00580180b000c1b381b06be06ae0cb032f03610c870e8367206c2186be81b08606c3270860b5c1bf81b031f1a606ee0d6216b81b0d6a06c10c317105ce01b08601b08606d08618782c701b1086a06c2181b01ad0b1c0d86b1103610d03610c036a021a0c1c2ef015f86b208603685fe14241ac00d83580d815f8d3114056e15786b0361ac0daa1ac06c1ac0d86b4803603580361460a3c0d828704ee1ac06c14f86b206c28f02610c0986b0a1c2180986b09bc0981b0a5d40981ac04c3581b0267026021801306b0130361ac25f01b10130d68430261ac80d8430361ac2181b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := rdLv WT 10 64 0x53a02850023a9c249a8011d4e13d34008ea708fea0047538428500a3b1d01428011d42400c4532ea102d01881bdd42f00c40dee2400c4243c750806212193a9c801037f1d4e820040deea708040de0c5d4e10081bc13ba9c201037c9d4e12004242ec100c423f2750900211f660806211f04eea70900211f7508062067062ea12006229775090031147bb1c031033827753900206765384801033bb1c801033821750806206793b00620670432763806206793b04030410cecc720040ce855d42400bb91942400bb9033bb1002ee40ce085d812440306793a9c6f5002328402f24062ca100bc924ca7d624008ca1204098817dd4205a03102fba84031191b285e018817dd42018864d850400d40beea120060a617dc50400c8ac8ea12006246376090204c40beec17806205f7608062193042ec708062321763840310c9ba9c80102ff1d4e820040beea708040be0c5d4e100817c13ba9c20102fc9d4e120140beea709004564763a080102fba9c24005485f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 423 118 0 0x188ce22f81b48580308600c8580310b00606d016113c05f00606c0580d80ae21380580308602788ae01600c447011c02601f80310d6111c00d2762038030d621f841f0061ac42f082e00c1ac43707fe00c4359430d6036101c00c4370261ad20d30d628606b0d301b042f069943035885e04c80d621620f805e02c019081e00f81300606c04c40726600b80580302620b835a406986b143035869a81ff86b2860ffc1aca186b0262161ff801e02c01813041ac30c22c06b008b0130360000c1a600601ac0180b28630c0360000c1a6000302600602c00c098000c0980180b000c0098000306980184300180d80301606c1ac3e70360d606c06b200d80301606c1ac3d70360d606c35800da0d601e781b0dfc29701624c0183bf03600308600c0d81300b00600d87be1ac0d81eb86b0360d619784ee1e7877e00c32709bc0d642d03590b403590b40da821862e13381b500642c3582180180b0c3c25f043) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := rdLv WT 10 64 0xa7090007a0add4e1200416aea12019901e823750918203d046ea1200416a08dd4240080f422b8f51200607acc100c41e4cc1580620ecc1201831077509003107660900349b20eec1200620f19dc48018838b166080620e3ad9821de03107660904ff0623aea12019988475d42460c423aea12006246976091a3108eba9c24008475d4200f3203165082780799194200f3249942b007991942400198f323a8480607991d424008bfd94240157919424007982b66090055e4042ec12003cc5c91d4205a031026ba85e0188135c50400d409aea1ee2400c135c50400c79c8ea1200621d7753900204de3a9d04008135d4e100813418ba9c201026827753840204d93a9c24028135d4e120079c8ec74100204d753848004d2d2ea709006d24752cf1200609aea7090009a1f5d424006084d66384800c109aea120062329753848016123a848039d2329c80106ef1d4e820041bae2824d400c475090031204ba848018902dd427b28011850142801a8ea70a14009c7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 394 141 0 0x4301b528600c06c00c0d843129c00c2181b08604c0184312681b00301b0430003036000c0580180d602c00601b0d600c00d80181b0000600580303622c000306b000c06c2180181b00303604c0d80b127c80306b216000302600602c00c0980300980300d800603600602c000c0980301300602c00300260030036001803600c01b00606c0984303600c09800030130000c0980301b02606c0980d813000c21804c003043003010c04c0180b4087003f81300623f81b123c21cdb0868139c604c23b81b00302603780340d80b047f11dc0181aca180d650c0db38c0da1ac01821900602c10c8586b00608604c0d81308642c0981b02600d81304303602606c0981b00980ce00c0d81ac218030430000181300602600c9d80988ce06c01600610c06c058000300d803022f81b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := rdLv WT 10 64 0x29a201075a94d10ef01144055262498a6849100926110101882c5844040624858b880606b2162c12440303590b17100c10642c59822020304166200691a0958420c0620b161030624858b88067024930f5100c45dac5347a8900230f5100c4062ca12410188ca124101880c5d4124403141062ea100c45e6c3d4403124ca11010188ca11010189275049100c0d64e3d44801a8ca100d41d6ca10ef01a8cc12410188cc100c45e6cc100c0d4e8c9d840406202193b02480c0d410c9c40310138b166388080c493b1c1240606b2770f51200465384020eb653843bc04653824809266088080c0bd9822020302f93a840b406203d750806203d086ea17806203d750806203d072ea120288080f5d420181e82b938a0801882d5c403105a83165080620b593a85601882d5c4800333105aba8480105a897750900122416aea7200407bc753a080101eba9c20101e8317538413c0407aea7080407a09dd4e103b0101eba9c20101ec9d4e1580407aea1201a203d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 750 151 0 0xc00218186086061803580c30360618035808606c003400d8c30036000043006c10c00003600c0a2e1ac0003005b0039860d600303600601b0061861ac01806c01806c00c30c0d86b006c1ad11a01b051830c1ac06c098006c06b003604c01b000c0d80060c3003036000c30c358318018c3000602c00301ac01600d0d60000630c018c300303600c0d80180010c00c08600606c0181b00306b063003186000c002c00c0d8006283806b003063001600600580181b01600c35a0a38130d3000600580301b00180b00305b003186027b800c002c0060d602c0189fe1ac00601b001600602c00601b01600c0989de02c0181301600c0d86b44681304bc4e701b000304300303600180860060d602c000301600c0980b000c009800300d800b00301600c0d80b00602c01811600603600301600688c0d83581b006186027786b02627386b0004f70061ac00c00860003035800602180184300181ac0030d610c000321600c35800c35801808600610c200182d80060d6006143580d8018006c09803137c02c00c3580b00301600c35803135c02c0182180301600604c4b703600c04c4af12604c00c498027c04c018066401300301600c09a06c0181b01600c4a702604b821809803266a2cc0990360164ec4b7025780303580303580303581306b093e043) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := rdLv WT 10 64 0x660c405f204aec460c0bc7e82575084580c405eea102d01880bdd420188ccc18ba85e01880bdd4201880bc23ba840176405f275080606a0be4e282006a02f750806a02f938a080189b91d420189b924ec102d01880bdd82f00c405eec100c4dc9276005d901782193b00606a0bc10c9d8e0181a82f93a9c801017f1d4e8200405eea7080405e0c5d4e10080bc13ba9c0202f9329c201017c9d4e1201405eea7090026e4763a0801017ba98e01017c9d8e0101782193b058310f1c9d82460c78c7ebb040276606b2750804ec80c5942013b2499424009dd194201890ad942ac603119678900066623a84806881f5d424003187d66080620e0be4ea100c4852ca708fc808ca15610188ca11b101815b29c236202328480529311d4e12004f48ea1209e9011b3104f4c0bc12b28401824062ca104f00c1232840182493285600c123284800331824750900c0c123a84801183b2848037b23284800c1056cc1201a18247509001820bd8a6890023f5629a1244024216
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 616 164 0 0x15bc0180b00301600c0c74661ac56700602c2af80301600c35803026155c0181314bc2a781b00184301600d0d8a8e0061ac0580314fc59800c53702600c1ac00d1981b0130060262ab9157c54f14fc00604c55f00604c0b61ac54700605b14dc358130a20d61ff800c0986b036a00c21813166a06c0980308600180b00300d8a5e1ac00186b00301ac00061ac00c35800c0d600d0d6000181b000c021800180160001806c00180b006000d8018431a664c10c0000300a7086000183580302600b00302600000c1a60061ac00602600c036000c0580300d80b00060b6000c05803600c058000062f600606b00621600c0d80b0060430000c04c006006c000c06c00c0d80018005801813006004c01806c00180b001806c05800180b0018130058006004c006006c00580180b0018006c058430360430001801b00580301b000b0018016004c003043000602c04c00c06c0180b000c10c00180b003006c058000c043000c1ac000c06c01830c0181b08603600c06c01810c000300630039160d600300da00c030c0186186b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := rdLv WT 10 64 0x50402808d94205011c9942b02808d942462808d9424501183f650900a053046ea1201487eca12006968c282004a02375091825011ba84801029823764100c1011bb05011282023760bc0202366411820236532d8202366091820230d6ec141040460fdd82002b047266091805608d996c1010823665b062045652004e045654100204565080406211594209e020456508049045650ac02045650900cc811594246081159424101f84565090005611594240281159424009408aec8200408aca6090407e115d824101083f08aea124301022b2849140408aca1234408acc12071901f845750900235908aec123f0188ca22e201018b288b880493288b8900cc8ca22e24608ca22e24028cc100c7664ca120076554240076938ea12003b48255c4da84800ed23a8504007691d4200ed2031650803b4926509001db465090022dd6608066f2493a8480688465d8010e6202f93b006202f0e32760ab780c0be4ec1078310178257
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 1133 174 0 0x1bfc8377a373803086189c00300583678000c24c00600b00612600300498003036037b80300d80303600180d80b00603620200c0d80180d8098218dbe0003246b8c00c6bf49681303604c0d8430098c3e36c0d81300d81303601301606d12680308600610c0000c04c2180303600c036000604c0181b006a24c0d8931200d803010c03600635b843060715fc01a06c10c35780302600c21893400608c0d82b00606c00c09a8bee00300ac0068f3500301600180d80303600c1581b02b00610c0003586003000d867f00302b00d8a30060036000601b00634d05606c0981b17bc1580060ac00c0580180fb0060051808600061a600606c00c06c018518698018d300181a60c9e00c34c018d300323a00001b3b00032f9063f4189c3038001ac3000061a600622600197b0060d6000c6980cae00c698018698000634c018358000616c003032600197b0060d61a6000634c064f0060d300301b05e71a600c6980306b104018d300304300311318dc0184300004018d3003043113003086000c10c01a9131a644c698c5e30f8218d322634c8980d31131a60080308600684300610c000c2180308610000350430360001ae3003508606c10c800b0060bde80b0001ac300681b000030d300301b0698031a600c1ac0000c44c00c64c00c1a600cbd80305b000031130003010c001808c179c006023000062160460030460b9e00c35800c11800c0460000310b02300182305c70061ac006408c018023000181a60018118006046043000000dd98037660118000000312304300186d810d200181182e3800301180068100d60002000010c0181b04681b006161c0d823480d84304606c84303608c0d801857f04606c01808c35893023003036408c0d80301186b1260460068230360512606c49806c01808601b000030860003042cd0d803436026) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := rdLv WT 10 64 0x14c100818c13ba84806885a5d4e13bb01194e13c301194e1200e9c8e2018809d2fb304efc062027760cd100c1cc13ba9c201177b29c277a0232866880404eca72004153c753a0801054ba9c2010548317538413c04152ea7080415209dd4e103b01054ba9c201054c9d4e15804152ea12004152115d4240344152ea709001520add4e1200451aea19a240054b304801a45b3048d188865d4e12004432ec1089418885dd8211282071046ecb051c1011b30483110b83f7609040e208c1fba8481024046ca102d01011b28402023086ca17804046ca100808c1cb0a080664046c209e0cc808d54206640472650ac0cc808d942410118b3650900cc2d9011ba848066468a08dd48c1011f1950460808d942c1011831650827e0808d942c1011c9956c1011aa856c1011b284820230d6ca123040461add42405b20236509180b64046ea123040463f5d4246084d411ba848202307fc750a08202307eea10015823932856002b046c2403305608d54246015823650900ac1183f6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 982 226 0 0x308634cc984300001834c00c3580000317b0030d600c42c01821840f86b003205c0981b0d68c3203c0d800602180184300183580061ac21800030d60018218018430018c3000c16c00c1ac003221ac9d900e0ffe00c0d600c0d60060d600c3581306b03fb8086036a50c0180d800c0d80001821800ca180d603fb90060d642d07640580180698a3000692c0d800018098000610d05b7000c08c07770064b98000d0160b2e03c78031a600186b00018d300301ac00c1a6a8031a600604603c38032e600697314000cb98030160b1e00ede00c698e6e00c35800180d603600646980018698030360ec01810c32f8000c81a606c1d8018efe06983b03614c00c00d85303b036195c0001a6003023072f00616c010065cc006017300186980303600c6980d8018698e4e00c258003069800000c1d809800c83b77638f80308606c10c018430006cec00c6981b00183b00608600030d300606c76700606c0dfe00c6b70860001ac3000c08c00c318000c85b4b069a00cb9801809800c698030d300606c00c0d30030a60000c34c00181180185b000190b6e60031a600c02e681a606c75f0031d3c06981b1c5c258018dee006c2581b09606c000c9e00d30000c6980181a600612c00c0d864f00601a60061a60003a38018098a3a3900606c0018e8e076026000610c73f280307640184303604300634cb981b08604c01843191c0d80981b0261bbc63f03608c0d813072f00616c00616c000c0d6001818300616d0061ac0061ac1c9c0184b071700612c1ac06c000c0358034c1801a1ec1d80320ecc183b0f600018dc000086010061cc00c10c46c01810c000304300646c3591b0d604c0317810c5591b15646c043) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := rdLv WT 10 64 0x1424034441eea1201a225d74b2a1201a23a8480695b91d4c1201a056ea60900d51d424034433aec14a240344750900d1105ba8480688315c4da8480688ea5a2240344763a080688ea6081a2027753040ec1a23b1d0403047531d60608ec74100203f763a08009923b1c2007304209dd8e1005582104eec709000e6085d8e12002ac10bb1c207640421b5d8e10db0764042ec103b0101082776384820210daec10ad01010c9d8e1001a82193b1c2004104327638480035042ec70900082085d82b00808446bb1c2b101083776384196c4042ec758040432763848202106eec103440432760ac0d1010bb0480688255cdfb0480688ec1034404209dd820760d1010bb1d60608085d820181a86393b0403110dc9d42400818f8ea1410020637508040c60c594201031c9942402818d982018818d37bb04030730c609dd42400818c4aba9c801031f1d4e820040c6ea708040c60c5d4201031827653840206304eea708040c7275384805031ba848010318c57136a120040c6ec7410020637
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 235 260 0 0x200d03602d440da9421a9303602c8f71a664c00d5191de64c6981b086805a91ce46f80180b4800c0580d80317bc098235c235d246386b026835845f916e900d80352600c0d911e1ac8870261ac0186b400c0d8827225c3590fe000c3590ee00c0c606c358018630244b86b21bc01816c0d86b0030b61444847521ac10c00c10c0d808600608600c417909e211c35a84328610c0d943086413907e4ec0191961ac83700605b1861ac00c2d86b0030cb1042f0035a2cd435803086006413a1ac2194303680180b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := rdLv WT 10 64 0x538493d00a3a9c240282fdd4e120d6828ee82004a338504009475384025013ba9c20760251d4e1009493a9c2b0094750900d128ee12014056ca709044c14750900207f6538480103fba9c2400814dd4e1200417eec7400408ecc741002047763a015404663a080aa023b1d04008725d8e8200438eec741000b64763a080108dbb1d01128011d8e8200419eec741044c04763a0801082bb1d001013b298e100398277531c200ab04eec7410020277531c240055bb1d0076023298e103b206d7531c21b60ec8ec74100ec04753040ec0404eea63848206d763a0024994c10ad0124ea6384006b27531c2004193b1d0400927531c240020bb1d0b008ca60ac0208d7531c2b101bba98e1065b11d8e822c023a98eb00927531c24101bba9880689c764100d1194c8201a23b05040344750900d1134ba8480688165c2ba8480688ea118740344753040d1018ba98209e0d11d4c1034493a982b03447
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 495 297 0 0x81b5086803540da00d448cbef2f9d46072f3c83f00327680194b11fc22f83cf173e27689600c9d801966e4ec2465ef97ae43f8a9e0064ec21800630d2efc837169e00c0da0d62d1c0181b4bb721bc2a38b6f167e00c3581b4098358b6700682cbc21964e890d60862862084300303680355552860061e394301b0064b2728610c5100604c0181b504300686b2160005803133e02c53b80180b48acf52b3c0180b49da00032456780b006265c553a80b200c05aa00602d6180180b50030168032016200d17dd2768019016200602d618002c0188e701600602c51380194be5278a1868cb289c0180b27652388cb00018513802c0188df28fca3701600c4a1701b4a2700602ca1f500650b86580da8002c01895701600602c50784ff93ce900601600c9ef0d62a18686b00602c9d93be0368000c275c01600c4a7939e4df80b200c02c01938e4db8658a036a00c05934e8036897f526aa128e49f80062bb923e4b392be49b924e4bf92ee10c957253c00d1a664c0030434c98d303610d002d125e81b24) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := rdLv WT 10 64 0x14e12007cc8ea7580404aca1234404aca70861808ca70841808ca72018271d4e8201823a9c206080c5d4e104f0608ea708182027753840ec1823a9c206092753ac0c1194e1581823a9c240081add4e120016c8ea7200407fc753a080101fba9c24101f845753848203f04aea72002649c753a08009923a9c2002b04eca7090005609dd4e103b002b6538400572653848002b93a9c2b0015b38480033056ca1201a056ca70900d02b75384806015ba9c24001583f753848029b056ea709001c20add4e10080ac13ba9c201015c9d4e12004536ea7090020e1770a512014674100a2b8504028ca7081404eca70900a027753840ec146538480760a3a9c20524ca70900a49d4e15814653848b028ea70900a1c9750900d5194e1201aa3a9c24028415d4e12018a3a9c2402846dd4e1201407eea70844a0147538480099a3a8480503fb29c240281fdd480c4805194e120140a6ea70900a1317
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 748 395 0 0x7981b00031a607d78030698018ab00180d300634c0200c698018430018430003086000190b0061ac0060d306b0030d6000030698018698bd801816c01885c830061a63e3c351c0191a600c69803034c018d30060d301b469aab1a632780301f0e7bf81a60067679a7e15634d55801869aa00c0d823200d191c63f349c89869913034c3599ee00f2f1dbe00cbbf06b00306b00350d610d010061ac0061ac1e4e00ced706b00606b0078f8eef0065db80d60060506b086808030d6006d6c0186b0061ac78b8ee7006767835803035821aa8c6e00c08600616600602aa8218018598006a6c086a40184318bc5d785d38bbf02edc0035975e00c0d8ba700606c000c7ac00c6180318600606c0181b000c0d8030366b794300303610c018918e9739fc39bce57514dc7189c36dcd6744d37349cd1f33dcce7327c6438032765fb80194b319c62b8c4f183e4ec24601c6e385c381c6f38369cd4f0d47335c63b80193b086003186080d5f177e64b81c9e006a30d393ca1a00606c100727800cd57506b323c0181b55003186080d8f176e65f8c6f001af3200cddf50369bbe1aca1a00606c1000360646ef8d8700669fa835996e00c0da81350368035c69aeeaaa80180d8006086623981e61baaa8030368035c606d401843036a00c8c3e06d2401a30ba50c0da994eaaa96be50c00cc3f286329c06ca18986e0069435400c2180181b0400200ca180328600c62f943036a00610c0981b5) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := rdLv WT 10 64 0xa708278092753840ec0493a9c2f200475384800356538480041653ac027194e8580465384020396538560101cba9c20aa023285601046b29c2b008235d4e15880dd94e1065b1194e45804e3a9d04580475385601018ba9c2b00809dd4eb00926538560124ea7090020397538482037670a512000cc8ee82000cc8ce14100066477082780199194e100199013ba9c207600664753840066493a9c2b001991d4e1200486aea7090020b375080404e115942076020456538490c04653849140465201a27194240344e3aa080688ca14100d11d4206880c594209e0d1194206892650ac0d1194240344422ea1201a23f375aea1201a23a848068f991d42403445b2ea1201a22fb750900d11a1ba8480688255d4294480688ea7201a271d4e8201a23a9c206880c5d4e104f0688ea1034404eca7081a202775081d8344653840ec1a23a9c2068927538560688ea7090022117
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 860 502 0 0x24fe1ac09932649dc358c340d86b00642d18700308650c06d42485a2fe2f664c85a028642c2cd42161ac8586b2161ac080860483c837a3de8e38090091b921f090380321610f720ce3dfd1e746fc381c5eb8820417c7cf9e6e00c3580180d600642c800d03691ff45bd1df46dc3580d80321600030d68030d600c01a60d60061aca80186b02608eb869a35e1ac1186ff81ac0980d80302600c098018d310b01ac04d1cf469c43580da8948a386fb80d601a6036a0069a50d664c34c37bc1ac34c1ad167442d177003457d379c09a2ae64c85809a29e64c86b01b45bc358130698377c06b4858358018d310b0d60268a399321ac0da43581b02600301b5124375c06b034cf58f303634c001891a23e887a8cbe19bc8638000627648d10743dc698003091a632b80306980306980d8698018558f34018799e5e81b46980301b3c9c79a00c3ccf1f46981b469a8300301b1efe78b80303600606c00003032600197b0060d634c000061a60060360d300634c01835800030d600306983580186b000018698018bd80185b00621685ba13e0067879b7ea4d0bf542fd08741bc00c6999300354685fa15e84baa882ba07e0019e0e8139b6e6d7979e91de83fa0ce64c69806d3a801879800677f9b3e0d634c94c9906980180d800677b9b2e0d6a0061e60019dde6c782d835a64c69864c5ec64d51a664c699f5e00c06980d80698019dce6c3835a06c01a34cc9a01e06d086a8c9931a606d02f08681b400d51a664c2cd4d8218d33260fee10cd7752634cc9a10c0d90867ffa9332634c0181b0030366b7a7f39f9e00c2191ee4779fbe7e38fb71ace00d3268d32801879800676f9abe0d69931a619317b19300654699931a600c1a60360698019dae6ab8358d33260061a6aac00c34c8f303600c218f3) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := rdLv WT 10 64 0xa741002355753a08010e1ba9d04113011dd04009c653a0801082ba9c230602329c230602031753840b404653840b404062ea708042820c5d4e100ba9018ba9c24183011d4e12016808ea708042a6ca7082780854dd4e100810d94e104f01021bb8413c04062ca70900215375384801021ba852880404eca700809f8ca7400404eca70864808ca7086480809dd4e100907d94e10039827653840207304eea70802ac13b29c200ab20277539002027e3a9d0400809dd4e104f01013ba9c21928011d4e12001cd94e12002ad9429440ec0465381d809c653a00ec0465384020fb653840ec041f6ea70aaa808ca7081d9036b29c21b60ec8ca7201d809c753a08076023a9c20760203175081d80809d94e103b01013ba9c240083edd4e12081b594e0125c653a0024994e1780465385e0124ea7080408eca10ad0124ca70856809275384006b2653840203593a9c200419329c20041249d4e40092e3a9d0400927
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 958 596 0 0x96e93b492925cf8042fc040193b0d4f401ac3000062160ff7508570069932160001810b214e3e9d4229c018134c990b051d200c3590b00342190b026006843008978fef0030d600306b003521ac0224e423c00c0d600302886b034c1ac00c34c358019430358019430860006079803030c3580303600c61800c35800c1860fe70277ea57a8ee000447c7ef874b8bef533ca5b84edc529d46f0030360801821600303611171fae00632c01a8c340186b3dbce8f21606d47f517c000c5ec00c6580190b00642c01842c30d404c5ed3a3d203d5275e42d18f0c9a8ae42c84f203c42f082e00d4570c3501317b3dbd06b48580d6326515c85806b53bf511d4274edce7f513c01a87ea0f94370d640d90b03600610ca180da849d790b463c5ecc990b4050c85859a842c3590b03588586b0202180018c300606c00606c006001b006006c04efc7e7a7fe9f38000a07940709db8443c7e3a7ee9ef87378be7003186080fbf3d5c0186b00301ac00630c00c0da1ac61a7de9eb86b01b000186b0061ac0180d306b0030d600c06d449c3a6fe4a7c399c06b034c06d400d343597b0d664c34c397c1ac34c1ad3bf4e7d4edd3a70069cba72ba71e64c0da8c30d60069c38698393c1ac06c0031a62160358134dfcc9a1ac0da1ac6186b00180da894253e1c8e03581a610870265e983a58e003035a00883907f0e370065ef86b26ce4cfc264e00c35897fa57e2080182160061ac8487f9077089f0ace00d461a00c358030d67a79c4e42d317461d2df4abc000c5ec225c2af80190b40190b00610b51861ac04c0190d3071780d680190b06b003034d2d70d642c0358130064c992cf0d6186a0262f69c4e825e89ce9485a2fe1934a9c85911e0978aae273910e0ffc1ad2a70c3501317b3d3d01ad2160358c992a721600528f499c1ace174a5c0186b4a1d25f) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := rdLv WT 10 64 0x30403035437276380606a19e4ec70803fc1ac9d8215a03035663842b40606aec708060820d5d8e118920daec7081d80c0d5d82400c10462b89b6090030417638560190fbb046208d06ecc708c411a0ddd820ca6208d66384194c411aec70ac030737638560181abb0483101b8c57136c120c406eec708c404e0ddd8e1189206eec1201a3125760900d4fd23890031107a5d74b224015b988ec1211e834476091a31141bb0480188c65d8242c10188ec1201a1ae4760900d2ad23b04806a7a91d82403440e2ec1201a3225765b4620256638481c6407eee14a80138ca72004393c753900211be3a9c22500271d4e400870f8ea72089809c753873809c6539039c04e3a9c22c04e329c22d00271d4e40040938ea721d5809c7539002357e3a9c8019f271d4e40084178ea70873808ca70845808ca709001024753a002047653a0801023ba9d00aa02329d04055011d4e82004392ea7410021c7753a08005b23a9d0400846dd4e80894008ea7410020cf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 392 692 0 0x9778973ae9e0d6574702606b0361ac0d896b93de231c02570d6813316967918e95386b026129f06b02662d27702606c21809ae7e8fb88eb938e22fc3581b11301ac06d1cf22fc1ac046bc9b7116e008c0d808c06c08c8d3916e06d02662d18f02662d17f1160d606d14f114706b25bc21ae6e82b08606c15922e06c90f241c23fc34c3ebc018698001ffe00036768919dd524a48043bc05abcb5396af008738a0b578b4faa557d006cec0194b401b3b0000c858030d6003006980186b0000186b00642c00642c5ec22bc2b780310b555f491c0182300227e437c3b1c603ab5e4d9ca4b13aac4e75fa52ea8091b949627226e435cafba875b8bff517754eaf1b8e8035863a9d55751f1e9d3e69ba449199cd1f54bf714fd) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := rdLv WT 10 64 0x532c1441823b0480a200b64760906203f31eec41880ff8095d9041880fc12bb0403061933040313393304031330572760900313366084180c0ad982060c0ae4ec100c38415c9d8201815aeb66080620e1938900319d1c2cc0181a867043276080606a8564ec100d3741ac9d8201820835042ec12006082255cdfb04801820bb0560181a8217608c4043206eec120c406e255cdfb0483101bbb2c1441820217608069d24665b0617246609014702e48ec120035c5c91d8240283988ec12014545c91d82018d383593b04801a4cb2d112008dcc47608061e209d982023731013bb040332f04ecc155f018809dd820183982718ae26d82018398277608060e647c13bb1c030730ce09dd8e7d20307304eec70803fc3982776080615609c62b89b6080615609dd8e100c2ac39bb048018558c57136c12006156ec103b0188bc5d82076046e623b040ecc40da315c4db040ecc40daec10db076620c57136c10db076623b1c2076030737608062423660906206d18ae26d8241881b5d823101386d66384620270daec118921f2cc708c490f97
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 257 746 0 0x6cbbfa0ac05817bc28c1ac00a30d61f630c46c3ec0a30d62361ac6180a30d60cc5186b03300301b01600180b00602c618a300606c0180b000c01ac19800608600610c01ee00608600604c35a230361ac0d81340d81303666c1ac0d88b0361ac4581b0065dbc034c2ede02c4580d801a06c15a230360019eb001830c0bb386b02606c65a04c0da92e291ebaf835813521c0d81340d86b02632d45703604c0d604c3581b026bab8f343581b1e61ac0d8133169d7800644c1ac0d89c3942e235c3581b11301ac06d37f235c131f281c46780d622603581a6987919e06b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := rdLv WT 10 64 0x2ba84801820bb04616c0311d82b0040988e230e03101cb0806205d072cc100c407211dd8202b53101cbb0403101c951760ac62037e3b050b1880ddd823101c837660832d8c4e3b0500cb6311d820ca62039660832a0c4e3b0500ca8311d9601892e3b21601892760bd60188ec100c407327609062037e3b05041880ddd4241880dc2cb857509062037753046203106eea608c4903776080620b393b05601882cdc48018817459bb044a0c4e025764044a0c404aec01880e412b32c0ccc404acc100c45eacc11fb0188cc1ce0c189c7608b060c4e3b200c18811dd900aa0c188ec060c4971d90060c493b05e060c476030620396658183138ec85818311d82060c4072e230e801881add8201881ae4ec15806206b712005fcc40d6e2400c40ba1add82400808c35bb0480091206b76581831035b8900a466206b7608016cc493b056005b311c48005b3102ebb04847a00b647658180b662389000b66243d7609000b642deec82028808cc8202883047
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 352 752 0 0x130d681b02674cbefafae1ac0d9b300606c01806c48fc00601600602c06c016000602c00c0d80180b0130060160361ad79700602cedaf7e435af6e22c4e781b3b606c006b2d622c001b396435823137e06ce5801b06b001b01ac45823006c1181b01189af036bdf8098035edc0d800ce980b03600606d7af1e602c3581b01300602c0d86b0035efc3581b1161ad7b7116269c06c444c86b01b0d6281b0d644586b0a2fb800c02c00c0581b400c0d801600602c06c006016003036000180580180b0006005800602d18634c0d800c34c0180d8019b300180d80b000c34c01801b034c0d80301b00303600c459f2e0166cc02c0d80b03604602cd980319fc69a01600c02c06c0581b05600c698035dfc06c02c000ac00d6182b00182b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := rdLv WT 10 64 0x6084580c6578ec108b018f2f1d82400c6578ec108b1ce0311c4800813102ebb048226204c47118740040988ec10e70081311d821160102623b0422c0633e476401680c408eec1400621211dd82800c35423bb050400c355d900aa031021bb0500aa6209d760a032c2a988ec1055018811dd82820c413aec14065a0c47608016cc408eec1055005b311d829448005b23b20857a0311d8245310188ec80d9400c476088aa00623b0422506218f760a08018b9bb0403106784776410afc0623b048a860311d8205a6204b6102d018817598205a0310adbb0492c1680c47100c40ba10d9820185184366080624e10d98200813124ec100c42ab271187f00c4660bc15406238bc02fe623305e0188435d82f0117988e2f00c40bacc17802448cc178060c2cc1780620617609eaf80623b05e0183bb305e01830c9d820181acb8ec1400606b276080610b2660bc030356608060832e3b05001820c9d82f00c105982f20060c2ec12006083c760a0801820ba848018208597
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 425 765 0 0x4c358130360d604c3581b5a5c0181b02646180180580362bd8a70265878c340d8132c1c61a1ac04c3595ee2cc35803016c4fb12e06c05800c35ac4795be06c35a08cad7036623c11959e00c0580d835a2afc0d8118ab703602c019b300b2a9c0180d80b03600602c0181b009988703600c6a70165e7c543869f40d8098a7f03653b80301600c0d80180b036116c3f9db61dd8672d6011e6006911602c01a01b00b003006c35806d11806c005183580051806d8075fdc006016136f00180b611c619d301606c0180b47980b0061ac036c2b8f300310b03cc00d83f1868d2ec1b80b0c3401982f001600602d82718600300b0060058130160361e6016006c0fb01e84d23684c1acaa1a3d509830c0180b42688c6181344603688c6180d8c3446343a061a1301861ac0991b44640993fe03618688c7d8c308d93ee1f604c8d861803618686b1118c310b01b1e630c06c42c3cc30d0980c3204c9e718606c84c6188586b036079885879809a130c302623630c3580981b00981b277c30c04d) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := rdLv WT 10 64 0x284801a8a4dd42400a3d1942400a3d029b8f782006a328403520eb28554c06a3287b80d49328480233351d43dd00c1a8e282006a131750f712006262e2824f400d47141003505fba848c1a82fdd42400c14c5fba84801a89fdd42018f4d194236a03518504006bd194200d7a49942b006bd1942403035e8ea120147faca12006a68ca120035c29b284800d7262c2800c4a04771402a80c4a38a0801a833dc50411301a8e2800c4a49c50b00c4a3c1003128095d0089003128ea1200654a47820183128ea120288094750908e406238806a02b93090035070b2806205393284031029c9d42b00c40a6ea400c40a6095d48060c40a6ea120040a625dd42400489029ba8480188a4dd424008d0429ba8480147205371ef0400c4650f701892650900466623a87ba018311c50400c417eea1230620bf7509003113fbb10af406271d82400c4866ec1b280189c7609003173e3b0494500311d8857e03138ec122a380c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 698 791 0 0x210c00c0588000606c0803143006a06c00d016019df0c87000602c01933006675c9980b0000c0580302602c0030026000c0036002c00c0580303602c000301600c0980302602c003002680301600c2181b00663381b675cc9786b462f813315cce7989e06d9c708666dd9a7663c0180b40d84366fc00d12684300640d81301600d40d835985e06c1bb9006b00da809835881b013309c03604c31801300cbf8643800606c32becab80326600610c01864bc998058000c09cbb00604d94f00604c00c02c006004c001801b000c01b0d600c0d80300d803206c0181300610d9470001813006004c05000c48c502606c09806c003043327e001310401813080400c21803401b24600d85801a6340981b02600d862f81301b01303604c0d804c05980e30d92701600337680cbff0361ac05800d0d65fb84316600306602c00d2e7c0d8030165ef81b0d602c0065eb81b0d602c00610c05830380303610c05800602c00c6b7643c84362fd8ff846821900680b003176e16c02616c04d2ec04d8f70d603602600606c02686b174e08606610c0cc07b80306610c0cc00c06606c0989302686c24c01ce18cf02600d198002659f80180b00602600c05800c35781be02600d635ca1813480b00602680b00680580318e00712c00180b001848f26602c0003000b000c009a00c0580308606c01b17e59b81b08600340d82180181b02602c0180d80981b01303604c058bd381b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := rdLv WT 10 64 0x1424181583f04aea100c38415c9d424028982b6509001c311d94201815aeb65090005716594200bb202b93a84030350572750806213393a84031070c9c5001a811d850400d408ee2805501a8c28202a80d471410035082b8a0801a871dc504002d9a8e282006a11b714044a006a38a514100a30a0835a0351c5001a92650802ee926508060ef26508061a726141003524ea12002ee8ca120061a6cb2c4801a8cb4c4801a8c285806a328563501bb284196c6a328440ec0a30a08b00d4755806a49942b00d493a8483501bb28440d00a3410035012b2ac035012b20112006a328430c06a328420c06a3284801952d1e08060d4614100c1a8ea10306a49d56060d4650ac0c1a8ea12028828ca120288314750908e406a38a0801a80fdd4241a80fc12b8a080099351e0801a814d850400d40a6ea01a814e4ca100d40a72750ac035029ba9003502982575201835029b8900350298cf7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 973 834 0 0x418c5e1ac0598f70001821801808606600c05800182180d82180d81ee00184300602c0182d800301602600c0580181ac198001821819801833086002c0180b00604c3580181301600c0d8130d646c0ff0060260d6c7b80301606b3c3b1c00318600334ae649c02c019bb26e9c0580356e9cebf1866ec05899a00680c9ba7358e6e3d43adc00303600b003016d278030d601600d406a75781b0160066a781b0066ac058019d4e06c019ab01640183b3a7db5f00602c019a6e06d00b1006b5be68f81b00602c7074998031eb0000318600c6180181b00606c8036afc0d80303684cc018b300303600d6a9cc1f03600c0586a5c38dc003186003016d178030d601600cd87802cda7b68e000302600c013000c009a2340d8099c4e24c0991b0009a2302600d804c84d18602670f8930261ac009a13360e126004db0f385c0d80b0064cdb3700000604c018526c1c24c0d8099c1e24c098430026000c036001806c02c00003004c02c1b0f0d47b64ed8f8703800606c01600602da270061ac02c0193b66b9c06c37dc0d60001b396803672c0d893006c1acdef0360358006c000181b006001b0061b0f6bdd379c0d80b006001b06b002600606c009a0b5ae712604cddf01600c058032a901b0dd70d60006c0000601b0060360697d00180b086016000cd58627035ae00180d802c00c0580303602c00606c0181b0000181b000602c219a1f00b000300d800b00301600c0d80b0000c09800301600c05803002602c01a10c00c059406a7d1bfc70f12d43b4ee00c10d9cf59b7699d91765fda976a3c01a6a381b00602c80301600c6cc00d80181b037b80db69bc25801b3668031b669f803016100001ae3043401a880b006d2f9a4e1bbd0c3e33dc0dab46e4cc6e7400d9c713332ae00c998d07b36e9a0733ee006d17b44e98ee06c00184301600c0d81312604d0d8498653c04d0db42e04d9ef003466001343681331bc0061ac0580340980186b01600610d02636fb37eca38b26e10d9e706606c) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := rdLv WT 10 64 0x558183138ea85818311d42060c4072e282006206b750806206b93a85601881add4240081ac4bba8480106f86b750900206b85ef040306206b75581831035ba8480103596f7508016cc493a856005b311d424002d904bba84847a00b647509000b641beeab03016cc47120016cc40d6ea120016c85bdd56c1880959480a2027195040510119420a2020316508278510119420a20249942b0510119424051011a4ba9014418271d5040510608ea105106080c5d4209e1441823a8414418249d560a20c11942b0510608ea120288081add424051005b23a8480a2020fd750900c2ad23a8480a202135750900c39723a8483101f98f7520c407fc04aea820c407e095d424101f82508aea1005d82b93284030619328403133932840313305727509001760ad942400c4cd840302b072a20033302b930ac00666056c240019981598d712000cc2d9815baac0302b04ac24033302b04aca108301815b2840c1815c9d56060c0ad942b0306056ea120288015b28480a20c02b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 674 892 0 0x606c69b91e06c0186981b1a8f4018d33e7c0180b006df79731f1e7cb800602cd98f8700603602d1d5d206cbc380b0063b3b86e6cc018ebee1781b1a68eae00602c8f7f00602c39f81b4bc3901606c00c74f709c6981b1d1d7870e7e000c34c01600c058030058031a600c0d864f0001b3b0000200d618d43990f000617b0030d600c34c0018d3000c034c00c35800185ec00c2d8030d60030d30d600c64c0018d300300034c00c3580308600c34ce1b8d3b803234c02c0188d301b034c64f0061c2f709c0d30036f9da6f0ab0d3006016abc380181b201610c34cc984300606c04303600c058030360c8e697c63f0d31131a608c60c00191b01306b001811b05b1861e9e16c35813035a132360d616c2361ac30630c46cf4730646c0991b18646d1191b06b05b11b06b00602c6191b0d60018c18000c8d80982181991b0d63060b60cc1acf3f3061ac00cc55b80e006dfbb7de0f370737000006b0166ec00d42ad0cb001ac0031e3e39780b62ec002d84b00c185b0f6dff80302580f60063c5c1ec727012c0d803002ac0187b3066ac0d84307600c71f0862cd00620c1bff00612c4184b00580180b00604180309604018ab076001810c0180b000c0ec637000c0cc00188305b000602c0180b01323616c0180b00602c01936607304b03984b0030360731c5c025b7ce06c1568030967678030160000c010c01810d00b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := rdLv WT 10 64 0xa10080e4c8b28563101bf1d42858c406eea11880e41bb284196c6271d428065b188ea10653101cb28440c04072cab00c4971d50b00c493a85eb00c4750ac01764650ac0303565080622736141003101cba8403101cc9d4241880df8ea120c406e255c4da8483101bba85041880ddd42310188376508c490376508818080c59422060249850003331023b8a015400ccc4714a282000cc8e2003331021b0a000666249c5e0033311850b0019988ea100c41672750ac031059ba8480105989775090020df166e209e00666218d7104f00330b6623a848005b244d7502d01880959420188bdd94248e03119403101c8256820199880958413c199880959560666202565080622f56508fd80c465580404a11594218602045650841808115942400857c22ba8738306271d422c183138ea80306204775402a830623a852c100c11e08060c4e3a8168306232840b418311d42060c4086ea060c4971d50060c493a85e060c475030620396
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 913 914 0 0x161a606b00b01b00b03601600634c21ac058019db765d1ef40d86b771dd8f226479c3581b6c9ceda06c477c0d63b60d603676c8981b03580d30d603672d1c740d86b76dc1191bf0d606db1f39681a606c46dc6980d63961a60d60365cc1186981b0d603600306b000c34c0180d60061ac0180d8006016ecb80181b1d8f02606cd878019d3036ed3801bb0e5cd18703601600c3581b00060d306b00062161ac0181a60061ac01bb3e06c09801b2e601b06b45fc1000d8003002c001917703645bc35813006405803435801bb2e8b381b22606c35b5fe06c89af9e06c3591303644cbe386b036ec791322be1acd7b81b115735de0d603676c898358d30d6281b114735ce035a44c0d8226035834c3580d80030d60061ac0180d8000030d600606b00181ac0182161ac01913f1e600cdd81b406006226e34c0d8033d63cc0d8000191271e3c0d30360d302ac434d5006441c798030d303600c97374ddc6710b00350ff1e61e1cb98031731e600c5cd5065c0d80321ee06ce9780300b200c02c01a53ddd00b2860ec0181b2e66ac0d8d30063bf8d3206c21800697300580180160030b9800006005800322680301600060360031a6000c0580301600620ca02c000c05b80e00c41802c01834d00602c00c69800186980301b000c0584300b000607632f80030d300606c1d8030d300180b0a601600c06980303b195c001801a600b003016dff80309600b0018d300000c06b00580301b00180b003013003173000602c0185016000c34c0031a600c64f1a600c06d1a600cfaf1a600c2ac000030d3000321634c018d30060d600061a600188980185b0063260060698032f600c16c08600606c6980181b001b59ee4b81b723c0186981b0036b1e1581b001b57f20c00c6981b4b98e1885801879a8eee5cc018b9ae238d9a0c793e9c0180b00301600c0d8019b3001b52ee4b9036719c0180b00181b0ede034dc3f6fdce18731c30ab00d8d3) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := rdLv WT 10 64 0x5080204c493a840310aac9c50f00c4650bc1540623a85e0188435d42f0117988ea1780412eca1780461aca17802448ca178060c2ca178062061750bc031207ba84f57c0311d42f00c1dd942f00c40eeea178041bec287806249d42f00c1864ea178060ef2750bc03da4650bc0176465080606b2e3a8500181ac9d4201842c99420181a88593a84030350cf2750803fc1ac9942f00c0d594201882164ea1007f924ca1780620357508060832e3a85001820c9d420184fc994201f10832650bc03041650bc0304123a840304106ac287900311d42f20060c2ea179003077750827805d91942400c0d78ea14100303575082780c0d5942400c215942400c1078ea12006082255c4da84801820ba850400c105d42400c27d94230b60188ea1580204c4714006203965080407225d942009120396508041be0e594201880e423ba84056a6203975080620392a2ea10080e603b2840311a78397508062039822e28580620397
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 907 955 0 0x180b0069bb81300601600de9f791c40600c098e4b9c67136704dbc00602c019f977d3c058033a606dda74b9a6ae06c02c0186b036eaf8f5efc780302602c01a82300602df870030130eab8fbfbe8e800606d28140061860361e600cfbb8c321600600b0f30618058098058b98058018f301600c3edef9f80b509a2360d6753d4c13a9a7af638f4ebc5e84d446f7fabdfef7383be04c0180580344600c05a13446809a2303688dd4701b14d1c61bd7e3cfaf33a235509bdfeaabdbe0ebbc9e8034b980b0060160261d3f1402c00c6190160064cfc61b69e04c0580379bde371861ac04c8dbd8ef57a2303604c8d86b026f5fbd4e84c02c04c02c5cc6180580069730280b400c04c00c5cc01885800180b003216006a42c01a60ef4b81b297f813186da7bcde06ca2318318623697b9832360c3236f33a230ed7860c423604c8dbcfe06c09bcbef0f86b25cef3b81341ac06c04c12f12648795c098036009a23404d1181b17301b18621696f8c317321692234261ac88c85a04c8d838e00c04cf27bc3e000604c00180b0006004c3590b06fd00b0069638c3295f813186f1fbc6e1ac84d18602695b8930261ac009bc5e84c0261ac24c00c301306b0261ac0986b0f138130d604c2d81af004d09a0260d60b98c310b4abc618b990b142604d0981344604c85a04c02c018132160db81b12a70b60d604c0d81301b10261ac0985b0094b8c32662361ac59843004c06c0991b08602600c1a6000c1a60061ac01a51ef0b81b02606c04c0da50e04c0d93301344600360d693f80d8080cced7860c8d81b11b49bcc191b0033499c35813036781c359046bf781308604c35afce10c04c35a4be04c59b78eb78e04c0d60261ac10c61892b810c0099d33b9eedfa49e06c02c0186b0366cc0181b491c0180b0723c48dc123f00180b0d601600cdd80303600602c00c34c0d60060d62003234c086b00630d005869805800c06b00b06b01b00b03600b0d3035801600634c0580180d80581b016913b83e04c019da701600d0d602ce0b9ce71e5dc0f01b00602c00c06c6580300360061ac00303600c00cf86b00b0060d602c019dc776dd21f03602c0180b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := rdLv WT 10 64 0x14240040904bba8422c0633e47141001026238a1e018811dd5005a031023ba85001884847750a0030d508eea141003109750a080186ab8a015406203975402a80c4086ea1402a988275d4280cb0aa623a84154062047750a083104eba8400b66204775082a802d988ea14a201023b2852882a808ca141003e64750a5120016c8ea14100248575080620cf08eea102d31025b2840b406204b75089582d31194205a0a3e623a840b40412eca102d010c8b28452c16808ca102d0091232840b406215b75081680c4826ea124b05a0311d4205a0311a6ba840b4041beca11880c425b2840b4c406212dd42296020316508a582d01018ba840310ee8317508143c80c594205a0310a0ba840b4062ea4750906204b650900b4c4096ea114b402d011d420102189765080244810d9420106f843650808c4c4086ea100c4086835d4201ed204365080514810d9420185184365080620a3086ea100c49c21b284031021c0d75082780a29194209e028a4086ea104f01851b28413c0614610dd42400a29021ba848018518437
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 796 1021 0 0x47df036ad3e00c058aafad2e00cb47813186debc4be02c01c4af123902630c01b7be80b007127c47eb3b813186deba81b59bc098c36f3d435813036b2f8130364cc0986b595c098b36f1e23788be21f593c3581b01600cc44f10b86b03602cddf801ac41eb1b86b036ddba82358bc3581b6ebe20f046b1380b006dd380b01b2585c3581b6e7c0180b006e339b32bee00c059b8f000303cc0180c326de00c6186b00630c01830c048fc0181b21600c0d8030003600c00d8031e606c06d9c019f2e08db5f18606c99815af649c0180b0060ed889987f87dd53786fe18f1db857e14784bc247741c2ba0ee639731f5e17700604c0180b1cb05cc6981b0b99db0f387bd52f17386de1871cb17301b849c23f04676c058003013393ea006026099ba502800b013397ea005800c8501600018858059cb72a200c00b04b9800b4018016a1178134b980b00606c05803280b00606c227401c1be97301600c00b013394ea01405801a8f315275043f05f9133b641ae8e7fa0e722608c00185ec00c3580190b001805a64c85aa2e10b80b00604e0df000302600602c00c0980181b083d00b006813006103a922676c798a83a892e03fe90899db22704b81b21602c00d3260060d300186b001902786b00191a60435921740161a601600300580d60161811c3580586980586b0058018d301600c016402e1ac05aebf803016801c7c73ffe06c05803435805869805801a34c00580d60160d600701386b0ebb81003035800c1ac02e01f7fdc446eb780daa738f7e911a1ad511813006d4107bc358058030d6213759c658a6f8f6e1ac509806b2131486b4461ac058034460030d600c1a6000c1a60060ff786b01344600360d6a6b80d833000d883580180b2861ac06c04ca1843) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := rdLv WT 10 64 0x6090010e62e6ec1b2801881c5d82400c5cc38bb04033351e327608021cc0d64ec100c0d438c9d820199ac99820177303593b0401fe60cf27608021cc1064ec100c10438c9d8201a3ec9982304193f266090010e6082e15c480182085976090030410e2ec158439880ddd823117c837660ac6207106eec1065b087311d820cb631038bb04195021cc4760832a0c40e2ecb00439892765806207193b04810e6203770ae241880dc2cb857608c42d60ddd8241881c41bbb0462481b85970aec1189206eec118208375658a4988095982106030f166084180cd85988fc06202567e221060311982400d2d5982060c3c64ecb03021cc476581831038bb2c6af062332c0c385311d96060c4622ecb6071988ccb60c2e482f5d960a20c105ebb0480199db3048060ccedd8243b53101fb8806205d4e6c23102ec81bb5b06205d04aca108b018caf1d42116031e5e3a848018caf1d42400c7978ea108b1ce0311d424004090b7ba848a9a0102475090010241beea10e70081311d421160102623a8480081220b7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 313 1103 0 0x6c0ec7e70360ec06c09911861a23006c7a1c35bceeba781303604c84c0d6006c61835803628c4597ef1865f9c06c76c06ced801b1db01b1cb01b03b01b20b17cf03619606cbe386586b036032c0d80035800000014603600181b000603600630c0d80180d8018818118e6780301181b023000603600613600180d8031b300601b00670c01b000c0d8030366cc019b306980b00603600b00602c006bb78bb788b03608606c4581b00300d600d80d6003600c06c0181b001ad9e1ac618135b1d03630c09ad7e1ac098b3026b5bbc2e06c0981b026b5781b00b0061ac3ef81b101606c0181b5a9c0180b0030165a5c01823) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := rdLv WT 10 1 0x306ca0021cc47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 1105) (nx := stop_x_5) (rdH 157 8 11 3 1105 0 0x363f783b) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1 ++ stop_d_6_2 ++ stop_d_6_3 ++ stop_d_6_4 ++ stop_d_6_5 ++ stop_d_6_6 ++ stop_d_6_7 ++ stop_d_6_8 ++ stop_d_6_9 ++ stop_d_6_10 ++ stop_d_6_11 ++ stop_d_6_12 ++ stop_d_6_13 ++ stop_d_6_14 ++ stop_d_6_15 ++ stop_d_6_16 ++ stop_d_6_17 ++ stop_d_6_18 ++ stop_d_6_19 ++ stop_d_6_20 ++ stop_d_6_21 ++ stop_d_6_22 ++ stop_d_6_23 ++ stop_d_6_24 ++ stop_d_6_25)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8) stop_l_6_9) stop_l_6_10) stop_l_6_11) stop_l_6_12) stop_l_6_13) stop_l_6_14) stop_l_6_15) stop_l_6_16) stop_l_6_17) stop_l_6_18) stop_l_6_19) stop_l_6_20) stop_l_6_21) stop_l_6_22) stop_l_6_23) stop_l_6_24) stop_l_6_25)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1601 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := rdLv WT 10 64 0x182b00c40eaec120183103ac304edc0620757608d980c40eaec120042cc4760900216620758608d98014988ec19a201892760805ecc493b056017b311d8240305ecc486090031220bb040310abc9d824028e988ec7c22400c476080394c493b0480188b7dd82401ca988ea12000a49c750a08002923a8400524062ca12000a480c5d4209e00524650800a492650900052493a85789000524750ac005246509000660a48ea12000a48095d4240300a48ea12000a46b91d4240081d594240014903aba866890023284800292f6475090021576509001ca46509000520ad94240014d194c10014924ea609002075760800a4808e4ec12300a4808dd82400bd9011bb040052605f2760900302f0eaea12000a417b3040052607b2760ac0052607aec12018052607b0c1200607a1d5d8334480181ebb0480181e9577609001ca607aea12000a41eb3048002907a08dd820029304d93b048018268757509000521359824001498b0bb04005260df2760900306f0eaea12000a437b3048002930677
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2965 0 0 0x1828c1ac087c01806b00306b00181b034f0d600c5180d800303600c028c20f08606c458218040e000c009800188b02600c5180d800303600c1ac09800ff80030026000606c098030d5c08c004c0188581300345180580181b00b01b00301b01303600603ee2cc21800c0581b01600f70007bc51a00603dc2180003002600c0980302603ce0030260030002600d01800c61800605180eb80300d6006910d6000302600c098003000098030009800c1460d60030360014601ac00c35800600a300181b00604c001813010c000180d80308b02600c0d813000606c0182300e380000604c00608c00c045803026803116000c10c000c0d88b02600603600c0002180304600606c000311600c0980181b00606c00c010c06fc0180021800c0860060d600c02c018a300302600c78bb02600301600c058a3001301b00098030e0030026000603600c22c0980303610c00181b0060860098a303601606c21802606c0180000981b0004ee006dc003021c04f00b000c3581b006409803203600606c0071ec00c9581300604300002d700604c00c358030360a5c0184de06c093c00e198100308600cf800c9980184300610c00c9580302603f808e01600f9863003099c0f9811b81df01cf00604c01832e04c0f9813045c3580181ce04c358130d604c42c06b50030b5c24c18c0880980302600c1ac04c00c1ac04c3581b013006b0261ac0986b00ee001f802606c09a00604980d801325602608601303e620000ab006c0f9811780005581f3001be0000d600185b0060a3c2d80184be30c0072cc089c0eb80e380302600c18f0260bf86b003059c09821e1ac00c0d70261ac0986b02621604d400d02606b1260b644440260061ac0181300603580986b03602600d604c358130d601bc0037004d00302606c09301b20260860132560260860130000db1809800c0498000302600610c04c00c95809803009805800680d606db1800156035806c00714c087c0001560057c006780003593e608ab03600606c00c06d003093c0d80981b00301b1f3085c08603600c0980340b010c7cc21818e1a60086000c2ac0181b00181b00315610c006043003021801869805800186b03600c81300308600c10c030e0064ac0980302a415603600606d003403602606c00d06c20f0500157010c0bf0d300430003036003086000c00980302600c098003002600c0980302600610c01813001804c91810c0184ac04c003409801a1ad02600686b08600c84300642180986b05dc21801829e04c10704300610c01816e019c005e04c08604e19800e3d8030430068813006a0860c380b702610c01a6b086e2c0980003021803001300604c0181300308600c009805800606b081300308603600325604c018008600625610c001843716400201ac00010c001470002bc01ac02180000c098003002600c09803026e2c00308600c009810c04c00c9580980068101ac0d800860009f800a7006b00364ac010001550205581b000010e058800004dc004f821804c6980010c04c0f98100d6000010c00e499f3080002192b1006b0000086007cc0da04c00d0360f981b006401b0256240180134208620958130d60130d600d813123026000c17600c0ac0186000305d800c0980302b001805800c0ac00c0618000300b000c02c006016600619600606c0000c5980182cc000606c00181180181300622c0060260018022c0185180300d80980060368021801851821800006026001806c00610c0182300604c001851800c051808780030d600602642c0041ac00f003043010700060d610c000c00ef086000d0201ac00008600399620000804325606b000869ac0043000604c035c00604c00604c02c006004c01801b000c01b00cf003006c00601b00b00603604c05f803086005b800300980800c2181300181b0000c10c02bc100650c06b0029c00601b000302600c03600c0981b0003009f03600860013000d02600681b409801a03600c81b006401b025624018013401813006813412b026035804c35803604dc592b026001809800c03600c0d801813000606c04c1ac0980378c302622c0130d622c002602c0d8459000986b0019c59802610c04c06c218098458098430009a4c6a0406b036000008734c40000864002b803580010c04c0d604c10c0d8098045982181300d8001300b0360260d604c00dc61813116000f0098058036004c35843026005e32c003e004c06c358013146009885809a066a040006984303604c2180d812b1035813001a64000b80000cb003c00a301b405188cb0358a30106b21643581300b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := rdLv WT 10 64 0xc100c4918b760900303d316ea59a2400c476090031187bb1668900302f760806217193b0403079205970aec100c1e48e20183c902eb284030792329820183c91d820183c9010bb1c20183c91d82018831d982018831c2fbb041ec06205970aec107b0188ec15690188c20f603102eb2841ec062329820f60311d820f6031010bb1c20f60311d42400c40d3c850a0801881a614201881a418ba8413c062069750806206993a85601881a5d8201881a410ca182b00c40d208618e100c40d209e18e103b01881a618e100c40d3286385601881a614e120040d2ec7090020690430c100c1a417c9d820188cf64ec7ce201892760807bcc493b0480188b85d8240284988ea12007bc8cc100c0bc97c9d8203933124ec7c6201892760900a32623b0400526216b760900a36623b04021e6249d8201f13124ec10014981ac9d820029304193b048010f311d824028b988ec10830029311d8240288988ec10300a4c49430480188715d824030621c5860900c395312182018872e4ec100c490757
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2334 108 0 0x61161ac61801901800c11600d600c06c000c01b0000c0d800c5bf0360000c8580301ac06c018006c171c018086000c0580184301b001813006006c0581000602c01801b0000c0003600c0580006006c100610c0d806b00601600c116006b0361161ac03604cb186b11604c16bc054f139c05af001b0a5e8430016bc1001b428b8430a8ea009be06c2cc006c00430135c000000000d8043001b0550010c0d8050f021810099e0001ac04000004322978a2e940000d8043141c50004c700d821801b00027f82184bf0d65036008613fc0d606c086281b00431427f90a0096e1ac086281b0058d03652434c06c3580361ac0d86b003606b140d8058ca1ad03643581b035800361ac006c1ac06c1ac0d806b006c1ac06c1ac11dc06c65810bc023b8000d841f409808ee08036032c06c6580368407026109c2cc00d8006580d800146000000000001ac06c06b0360004302600000000036010c006d548580d621601ac0043003600ffc0d60086004001ac0021804c883e203a500d806b001b0d60000d80430fdc0d804300001b2161ac03ef043035940d8035803ef0218a06c10b00d62161ac043141f79000d61e380b00606c0981b01308604c10c04c0d877e04c0d93308604c4cc2180181301600c0d81db8630260cc0986301302300cc00c098630030261ac0990b01c3801303640013200d835875e0360cc0d86b001b00cc00c0d853003036006b01606c018ab006006c0e5c0b604c2d813002d8018130b600604c35813216037f0204c0d8001340d813001b06b0e3c0360d606c35806c009600606c2580181b003580b03600c55803006c16c02c0180b01b00602c0d874e16c0985b00302606c09873e28c0d8a30030361cb8a302616c518018130b600c358130e3c5181b14600601b5155408650c10c28610ca1869804300328604300610c018a184300328610c858430d6021830c016c00604c0181306b003026028c0d8030c016c04c0180580304581b0061ac0580180986b006036011604c01a030030c3000c008b00006045803026003006c01822c000180b00604c0dfc00604c0060013006001300ddc0018013000301b00611604c0181b08600c036000606c018218130000601300606c0180d8130006002600c0580181b000d0205581b0010c01b0256200004304ac10c12b0430098d300086026006116001809800301ac00602c00c11600c358018458000c0d8030001ac01805803008b0d600d018018618006004580003022c01813001803600c22c3580003004c0d82b01b0031f30001800980000604c018130063e60030260030009803000980000c02600c0d80301b026000c09800300980580181b00606c00601600cb180181311603604c0b3c618131160047c04c08b004c00c35822c00dbc04c000181300604c0b1c00604c00601300181300601860d9c19f81311603604c0afc61813116000f009805803600c30261ac0986b0261ac0986b023026056e30c0988b01ac0980b022c00d6116400130030260d604c0d80580d80181b003008b01b026054e30c0980308b006b011e000981b004c0001804c0181b00603604c00604c00601600606c00604c0006004c0181300604c09fc00604c0060004c0001804c0181b00603604c006002600c0580181b00604c01813097c018a303604c5181238b30043002606c02c06c00c01303610c06c02c00c058023f049c14610c00186b0006146036010d600c0996301138003026003009800186be036002600c42c0980186b026) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := rdLv WT 10 64 0x50806206f062ea100c40df275090031090bb0403103782194304801a6d91d8e100c40de09e18e100c40df285384801037bb1c240081bc10c3048018847dd8e12006211f86049100c1be4ea1200620677620062067042ec1200620670430c720062067763848018819e182018819e4ec12006206742b0c12005dcc47609002ee6206786049120060ceec37a201892751bd1200623b048018916dd86f50031010bb1c6f500311d8201793124ec120062215763eb1200623a84801792331c2400bc91d824004398817e182400c40be1c6182018817e416602bb0403102fca182018864d982ad603118403102f85d93a848018817f90a141003102fc28403102f831750806205f93a84801a817dd42400c8ac8ec12006205fe43050400c40bf0a60806205f9430403102f8219431c2018817c13c31c2018817e50a70900205f7531c2400817e18e120040be08618e1200615217e18e120066ee486080605e17e4ea1200607a17dd82400c0f42f8218638480181e85f85090031eb23b048018f59010c31c2400c7ac90c1200e7cc47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1889 185 0 0x1b07971a604c19809835800fc098198018131d5c00c34c08c0990b0367801303640980d800981b07871a60d60260d600370131ebc00c098e3e0061a604604c8581b1c0813006c026086009a066080d30360efe34c3583312b019803583300270d60198018e8e06c8581306600d3006c018430160cc09843006638b8030261ac0580301600c2180058d3002c0d8001a6000580300b0f1e04c358ece00604c73f00b00606c218f0e04c358eee00604c70f00b0061ac2180da8920d30430d614306b14301ac21869a0061dbc75f0d61afc01839b8e5e1ac36b80301a608606b1c9c0181b00602d06989430d614303586983581b00b01b00301b1161d9c01a606c00c03650c10d694301ac00c42c1ac6181b0d60458036f86b006c045819a1c7c00d303607371cbc34c1ac4ac035869800b835a006806c85871f006981ac37b8031bbc0584ac0d604c06986b15b06b0d307170358dce02cad86b033034c358e4e06cad801c5c358e4e56c3580580321606c3580b03602c01819a006989430e4e1ac28601ac34c070f06ff06b2861ac45870f286b0361aca186b026006216186116546181b7c08b003c01805803008b01600602c1161ac018dbe01b0211606b40186b00656c0981b0d602c000180d88b02600c01a62000c006b11650361ac0180b0061aca183592b032c06c1b7c0028c01ac036106b00030022c00030d6006003600c1160000642c0181300308600c0d803001a60030860d7e01b5c00602c00c21801804c058000602c000303600c0581b01603600303600c058000602c00301b01600303600180d800303600c1a62000180d8000302600c09836380030002600c00098000c35800c0d8034c06c00603600602c000311600c0980181b00606c0180d306bf000c2180181b000d0200034c00d80200d3006b04ac1ac00c009804302600c218098000c0d803069800c06c000c03694c0180b16dc47f03600c0d80b4a62d388de06c0580d86580301603600c0580306b03632c0d80186b00000697036197c32786b0017dc0000003658c0000001b01ac0003600000001ac01b000006b001b0030d604c006b0006c1ac006c098c8e2c788ce00c0581b12680d84303608603600c4981b18fc2181b1a3c2181b19fc0181b0030862bb889e00c0581b06370c60d624c35801260061ac4980186b026039e0d600c8583581181b21260d642c424c0981b06270b60d624c35801260061ac4980186b026038e0d600c8580b089303604983590b109302694d12606c4980d830f810c8003600610c0d801843159c088e01b01301609f80303600c9180b00da5344981b12600d830b810c0da00603642c06c1ac06c02180b03625600c0d810c03610c0003648c0d855f10fc2181b11680d82180d82188b0c1e06c2181b00602c0d80303610c55710dc0d86b01b0030d600c02c00c05a22c06c3580b00602c0190b462f0d61160061ac0d90b46270d606c3581b00306b21680da8921ac10c80c0e179c1ac043400c2ff810c01810c5d70030a1e03ff0d6008622cc018058030b3141c3f713fc3ef08b03684300611606d08642c3586584580d606c1ac06c3580181b00608b0d600606c0188b0d60360422c4981b1260360862f3881b086000d84300601b013029c01801b01611606d08600c0d89303624c01b043175c06d00303610c06c8580d83580d804301606c2e780303608606c002190b0d602c0181b00602c22c0da10c8586b0000308b02600c003604c4003001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := rdLv WT 10 64 0x3048060799890c1200622ff76090055e623a84800f323304800f320217609001e64046ec120021cc409b0c12006204d0e30a12006204de42850400c409b0a100c409a0c5d4201881364ea12006a04d75090031e723b048018813790c1410031026c304031026821943048018ef84d0430c70806204d04f0c70806204d9429c24008135d4c70900204d8638480102682186384801826969863848019b492142400c1343ebb048018268210fb0c70900304d0fb0c1200304c135d812440304d93a848018b091d82400c584808618e120062c2486090073a623b02489003161753e51200623b048018915dd42400c41bbc850a08018837614e120041baec7090020211bb0a1200e1c8cc10a1400439890c10a1400c40e30c12013ccc47609eca00623b04284c406eca10a1400c4e42850142801890a124d400c475090031172ba847f500311d42142801a8ec10a1400c4e43050142801890c11fd400c40430c709e9a0062431c23fa801890a70850a0047531c2142801218e10a140080861820182086f65090031037f214282006206f8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1644 249 0 0x3600302600c09924e00604c003013091f00000c06c0184581300606c098030036026006c21801813006c00c245c0d890702600c000d800681300340da04c00d01b00640d803200d812b00608600d35803002680302600d026825604c218018013008604c0184301300801802680303600301b0001809800601b00181b0006013006000da5b9c606c2180300b00303696c10c06c0180b118e04381b02606c10c06c04c0181303645f81303647381308603f91ae00c0980180d845b8d306b01306b003b804c00c358130030d604c118130d6002606c8131a60013036114e34c1ac04c1ac00de0130030d604c00c3581304604c3580813069804c958009a5b40981b02600d844f810c400d809a69804c00c0d813003000d8009a5b40981ac04c3582181b089708604c0d813400c04c85801300043004c21813010c00be002648c02606c0984301b013036026223c0dcdb03610c0180b02600606b0261ac0580301600cad84300606c8af0261ac0980186b03650c8a70260d604c00c0d650c06d4490d60431110e086f06b008680184321fc00c21909e0060d6004301b538c5980300b00602606d02604321642f8130d681b00604c10c0981b02600d80990de06c04c0d813036204c21809885806c10ce00990b08604c0da04c08642c85f026006c10c040d809a06c013000d6030c022c01ac4580d622c0d600d808b0261ac0981ac0982181b084f08604d00302606c04c858013008608470130430098043002b802600d601600c2180b03602c04c2181306b4218030260860000611604c00c0d80180d8131001809801813006004318606c2180982188b03581b0010c01b0458358000642c0180d60260030260218000301600c004c02c0003016000181b00602c0d80b01b00181b00602c0d907e02c0181b02606c04c1ac04c0d906e04c0d9330d600604c0580301b508586b2161ac8586b17b0430d650c00d600642c0d600c3580310b0d600642c0d608642c1ac0d800642c06b10b000156006c02160002ac1ac12b0006b026010c0980308602602c0180d80b00606c7ec06c0180b000018006c05800600036000030001b0817000c0006c03580360006b0000000000100e06c04c06c0981b02600c82f02600606c0981b1ffc0981b203cfda02680181b10b00d90b01b01ac000360fee00218006c91800360030036000c05803003602c00181ac0d80310b001b000c01b200606c21606c42c01b01ac000360fce08606c05a06c02180006cfda04c00c0d81300303604c0d8130001b07df00218000981b01301b01301600c0980181b0261f5c0d90b00610c05803010b03600c7ef02622c0d90b0063f380da810c01908600c84300648586b2161ac8581ac00862006b08603680300b00605981b0010c000000001c1c06b02610c000d604c7a7013c7b700b00606c0981b06b01300680981b1e7c0981b26604c35808e3a3801813016) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := rdLv WT 10 64 0x14c10ef0188ec100c43a327120062021162ec100c40423add821de031010bb02480c4043277090031058bb0248806202776384031075bb1c21de0311d8e09203124ea704912004763848010e8bb024880605f27609001c66203d8609183101e8258609014406203d860904fc0607aec1209f830607b0a12006203de42850400c407b0a100c407a0c5d4209e03101eba8403101ec9d42b00c407aea12000ccc407b0a12006203d04b0a120183101ec28480181e82b7509003105abb0403101e82194305601880f410c30480185c901ec3048018d383d7638403101e827863840ec06203d8638403101eca18e15806203d860900d1880f614e1200407aec70900203d0430c12306203d0470a1200407a08dd8240080f4108238609003101e8458609003101e8bd80922400c0f458bb024880607a3add812443bc0607aec09220181ec9d8124560181ebb0480235303d7604912018303d850491200607aec1200607a745d82400c41d981244801883bb04031017c9d82460c423aea12006211d7609003108e821863848018847618200f33124ec15803ccc47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1730 298 0 0x803001b0060160060000360005803021803001b00601600c058001801600680c00630c001600c05803001ac0580343580300b0000c00b00602c0180b00602c01802c0180b0000030002c0180b00600b00602c0061ac2180300b0030d60060860003016000606c0180b03602c06c00606c0180b0000c0d6002c01802c01901600d0d600c05857b80301ac0181b003010c00602180181b000cf5810030c30030022c006b00181303600c08b00604c0184586b000c010c2b5c0018003580188b00604c00c35843000321600c3580181b00606c0186b00300430acf000602180181b000611600c0b6158e0000301435800cf58401821800c218000064106b40186b0030010c00c086006086003035800180860018359eb000c0d80001cc30003028c000c45835803240d636f802c00c02c0181b021951e06c10c00c22c01b0010c03610c00d897f08606ca4700602c0181b02606c09801a2b02606ca3f02606c99829fc0184300302602c0181b01328dc49813066026006126026039c018a7706604c48c0180986b09302302642c129e02602c00c0d90013200d835945e0360cc06c00c01b01be00c0cc00c0d86b000361ac0581b128e00c00d809942e24c5438098018498035c04ca6f0030261ac24c08c0990b049f8102606c0009a06c09800d835941e01b06b01b003001b019e00c0d94ce00606c358001b0d602c0d8937006027bc0d810c09818e52f897712ce07604c21925e06c0184301600c0d89d702600610c0d93ce40980bf12de008649383321ac10c0d84ff821806600d6010c05833121e00c1980b01300304303600c0506604c506680da4fb93be83312b06604c00c5ef033012e00c03300308606c04c0d8330967006c018430160cc0984303300186b01600c01600c058030d602c0180581b00602c0d80b03623fc08600b021802c0d80581b02180060358144e0061ac0d813287c0d835942e00606b02650781b06b281c0d895f010c036a026aaa4eba94308602bc0182180185e7286801943006b10b0d64ab8219430030860364f380304300604c0184312606c49881b40982180d801806d00303610c0000d93ae10c04c0a703600c123e06c002180308640d81300606c10c0181b010c0006086132e00c9580d606c000c61800608604c78031160860360060d600606c00181b00601b0261c0181b00601b0031860060458138e00c45835806c01822c00c0d801822c0181b006001b026fc0181b00601b11606c01803600086000364db843100003043002bc00180b09af0064ac06b0160001806b016003036002c003016000c02c01a22c00d001b006401b2562000301600c0580301600c0580300b01b00608606c22c80da02c00c05900312b000d06b100606c00c043000301b010c06c30c22c06b00181300608b00180580304580d86b01600602c00c0d801160025bc101b006006c01806c00c4981b1262403612ae0430006c0190360060d603621601b01301648f80303608602c01b0061ac8580300b01b00622c503600c0d83590b0000604c01813093f0006000130060004c01801b0000c001b0937000c0001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := rdLv WT 10 64 0xc7090027a624304827a6202376090027a605eec100609892760ac0182623b048060609890c120062307760900337b23a84800c12331c24006091d82400609011bb04800c1302f71200aa4c4629a124480119812440310b5bb0403107585970aec100c41d6e201883ac58b255100c41d6cc10ef0188165c2bb043bc0623887780c4162c95443bc0623080624858b049100c490b17092954403124ec09203124165c2bb02480c493b0440406233024888080c476088080c493b024888080c4943024880606b276049100c1064e2400c490b1715e2400c4162e2b00c4162cc100c484ecc092201892760808d4c493b0248830188095d812500315f04ae2400c404a2c5d81240624812bb04846a620257604910830188e24030620b176049060c493b024881831250c0928c188095c403102e8eb610ef01881758248806205d9389003381230f51200623287a8900311d41244031018ba84031075b2843bc062328248806249d41244801a8ec1ea2400c476049100c4062ea6080620eb7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2969 355 0 0x4581b006042181b000c04c400300d8006003600060022c0d805a00c03600300d801821800c01b010c0d8000301600c05862b800301600302600b00301600c058030002600c00d80006001b0627800b0030160030001b00602c0180b30fc0180b00610c0c37001806c0003006c05803001b030bc0000b006c0180058006c003409801a06d02600680d803206c019006c09580338b00610c00602c0180b40180b00680b4060b8086704ac09804301600c218030160040060360000c0d80310be50c003013000c036001803600c005803001b00182180030162000c05800c017de01ac04301ac00180b00602c0180b00602c00180b00602c05980000020862e1c00180d9017fe00bf705f380d606c0000008609581b9960218256006b003600c9180186180180116000311600301b00604580302600c116002c01802c00c30c59800301600c05800301600c0580301600c0580018059800184300610c00c45803006c00c4580302600c30c598086000000d600680c0000d60018021800000022cc000043030c00d80b00301600c02c06c0c30006b010c0d8003000d802c0060006c05800600d8000630c01800d80300036000610c01800da0301ac0d80000010c00c000d80b003016000c058030160021800c058030006c30c00000206c0000043006c0000a30b9f000602c018358018c3028c00d626c28c6180b003179e177e18600406400602c0180b00602c0180b00300a3001ac0062f7c5eb85e386b186000680c000c028c040039860d6003006c0186186b00318600b00600b00318600c05803061800301600300b000c22c01802ec000604c018c301b0060c30006c4580000036169e000600055f8000006c80180d800608b00606c018001b002afc0181b00600006c018000d968e58395de00c05803156e00d8116000d801803602c00c0581b05db845901b0ab70d622c06c3592018600458c32cfcb0f067e04caff2b9c6df11636f8130d60006c230c358061801160006b08b21ac4586b011600c0d80300a3000d603600605180b0030164ac30c06b03600c0580303580301600c05801a030061ac018028c00608600606c000d0180146000006b0030003602c00c05800301600c0580301600c0580d600301600c0580060045800001ac08b006c0980b00301600c02c06c08b0000d602600d018018618006004580035800c01b0061161ac00601600c08b016c00602c0180b14622c0d604c3580d8008b000c03600c0d801845800c11600622c00c03600c45800c098000301b100601b000c0d80303600614600c0d80303600600174e28c00c21803002180000606c00188b03600c0458018045800c0980180d80185180300d80188b00430030a3000301b000c10c400c30c00304580302600c01b0018022c000188b006022cb9f05180d803005181b000602c0180b002cc0180b00602c10c28c06c02c06c00c16c00314622c01b0045a3cc0181b14603600316300606c08b003028c003036001800021801803604c0580180b000c0218b3006006c000000c300000d8006000000000d80430036003005b001ac00604cb970060618001806c01861901ac0d808600d800301600c0580301600c05800301600c0580010c00c000d80b00300b003016001a02d5c03580000430064ad00adf0021800b370139e00d60010c0180b000b7f00600d642c0180d600c0d8018002180302180192b0006010c2cdc01810c00c918030260060d602c00c9184003006300190b01df00030160060d600300d6900321600c09801a1ac0030010c5980ad7021800b2f00001ac10b06b042c0006b021809800680d606c8580d606c0010c00d80acf006b0002c9c00002180301600d0184000c016c00642c075c0563800c05801835800c0980b001a41ac05803435803246100401813100606c00c010c00648c051c001808600c9580183580b006010c00c0d80000c02c0188b00604c00c0d803036006000860003036000c004300303600c0d80183580b0032460061860060045800d600302600c05a00c08b00604c0184586b00006000598000c02180188b006000d600622c01813006016003035843) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := rdLv WT 10 64 0x182106031017bb0420c06202f04b0c4030605e3f5d80c1880be4ec10306202f9431183101782576091831017825860900c18178fd8100c405e1764ea12006202fe42850400c405f0a100c405e0c5d4201880be4ea12006a02f750900313723b04801880bf90c1410031017c30403101783175304031017ca182400c4dc8ec01880bc10c9d8201880bc10ca18201880bc13bb1c201880bc13c31c031017c9d8e100c405f285384801017ba98e1200405f0c70900202f0430c100c43c72760918310f1bb0402766249d424009d9194c12004ec8ec12004ec8085d82400c50c3eba8403101887d75082780c40faea100c4907d750ac03103eba84800333103ec2848060c40fb0a120060561f5d4b3c480188ec1201a3103ec29c240081f5d82400c18c3eba8480101187d76080605f20faec1580605e1f5d88018178250faec4030605e1f5d824030605e1f6142400c0bc3ebb0480188382f7508fc80c46608fc80c4042ec708fc80c47508d880c46608d880c4042ec708d880c4760904f4c404aea12004f4c476090027a620218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2086 400 0 0x6184580d802d800c09803011600300b0060011602c00c0580188b03670380181b00303637dc086036086001b002181b0bb1bfe00b628c08b0a308b0a30045828c00dff11628c4586b343c08b0d606c22c10c00cdf70860060b1828d010c00c06d14600608b268381b010c16c1ac0180d630c00c0982d80d86b01600602c00c30c358c300301600c0580d8061813359c0180b0061ad03610c00c19a2b373c359abe10c599b6e0da700604c00c2180b0060c630c355c3186b22b006018c045c1ad1580186b0260c60461ac85833dc026e786b204c86c16c618351cd3f05b06b36bc01805b010f06b367c00c3581305b0230d642c19de050a0d61c7c09945643582181b0d37010c00c08699600c95a2b04300604300d80980432460ce704301600651590d60862cc34bc04325600603602606c04302cc008645600c007f802192345608606c4580183345610c458d2703600180b03600610c0580308b06b00181300608b00180580304580d86b01600602c00c408b02610d8c3347c3588b06c380186b00601600c05803445a2b16686b0004301b00301b0130360002180180010c0d95303605b0d60060b601ac0580190d82d86b345c098058130161161ac05941c5c1acd1700580300580301600c22c1ac00604c01822c00601600c1160461ac0580180b003036011604cd4f0030260d64360b61a8e68f8d170d600300b600604c020e1e69f9a2e1ac0030261ac2cd44940d60421803021803008680184332308650c06b0086006036a0018058032c8c0d8d0f05b06b00601600c4580181306b0160060260d6036011604c0d813414606c08b0204300604300601b0000181b0061ac33bc0060003580190d6001a040358008603581b00218034d600008000010c00006056001815800c0d80181b0000c04300301660006043000c0d8003043000600d800180b7e10c000c05800c09802c00c09803009800309302300642c18ce0098032161002600c036000c05800c00d80b000606b0800d8030d60c5f00601b000301600302600b000c009800309302300642c18ae0098030d604c0030036002c00c05800c00d80b0003169e006c0186b0627803003600c0d821999e0ec69973321c0ec01843311c0d80301600c10c6997304330fc003043000602c04c00c06c0180b000c0325c358018043061380301980000c858030260061ac0181b001a06c018c8700d800610c00180b00625600c0984300610c00604c01887706602c01998e34cc58043307c000865f8030860030437943000d35800c0329c35803191e42c00cc7f0431430200600d8001801de10c0001809800c003600b006036000634c0d803173063b81b00608600d8c37003043001845800602600c11600308b04e3996e00c1ac00c00d8018036003157e01b006137e1ac03600603600606c018063781b006010c000608600c06c10c0036004308b03600c10c9b7000c10c00180b003006c058000c218305c00c9af08600d0d60218018021800c02c06c06b008602c00c058001a03581b21600034c00d80ca700698035825600001ac0180b0000602c000c0d80301606c0580d800c0d803016000311600c0980181b00606c0180d31000603580181b000c110b02600c1ac00b9801b042c6478018173042c05a0958130d600604c8580012b00602c000180b0d600c42c000c0d80301606c0580d800c0d803016000311600c0980181b00606c00c0d80303662c400060d600606c3580310b006003600603618de00c00d8000c03600303600606c4981b12606c0060360068086001b04331fcc7703600c30dc0d8010c0d84300003600c016036) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := rdLv WT 10 64 0xa609182023753048202307eec12000ac11b304020210472760ac02021046ec1230404208dd824101082307eec1205c901082376090021df04208e182400cd7411bb0407126249d820189208aec15806204576091831022bb0483101f845750900204565304801022bb0480101084576092180c408aec12450188115d82468c408aec120038c8115d82400c46b2116142400808c22bb08b8806249d845c48c188ea22e24008ca6117120047611712004042ec120063b2cc100c417b2760ac03105ebb04830b920bd760901440417aec12006249717b0a120040462f5d8201876924ea12003b48cc1200622dd760900337923b048068c42330c13db01892765931200623b1ee8806249d82400c48a2ec1200aecc40430c7090057662430407066249cb3b040c189286090010e6202f860806202f2d6ec12006202f0e30c01880be4165d8201880be416602bb006202f9385760806202f9430401766202f943040303505f27608060820be4ec100c40ce0be50c10603101782576200605e09531bb006202f9025760806202f90258
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2105 449 0 0x400062c600c0d80302b0803036400605600c0f33d9c0184300181580308600000c91a8b00624b40d925879806c03cc0d8a34960006c03b9c6982181b079801b1e603602c0d80060800041460000000000218030360030b6000603600c28c0030160031160030033600c6987af803069800606c00c06c0185180181a602c00606c100634c10c42c2180030360062c600c10c000d35a8b00196300321634c10c92c04c0a31dbe03b7c0d321608606c02c0d821800c216002c0180010c0d800180980323b000c03600300d80003006c058030036003023000600004600604c018002303cbc0030b6006062c000cc5800c098358030d30031a61eae00c1a61e4e0000c0d87578d300634c00606c1ac200c69821889878b800610c001821800c8983c3cee71dbe34c10c6991300d3075f913034d08034c9801a34d3260068d304089e5869a10c01942180313ae10cc98431a602192b00181b0060ed71a63b3cbd8031d8eecceb7010c08000300b000300b001af2c00601600c0d8000606c000d458030b3000d7a60001a8b00606c000c34c40000c458d300634c00606c1ac0018898800631600181a600cc5800c0982d800311310000c10c0006bd30000df980303600681b02600c0d843000031a610c000c08600308600c218030086000c1a606c018b982300351610c01810c003406003186000303600642c08c00608c3a7c00c4580073f8030d600622c01813408c0180230000de1803786011874780196300060021801c33086000c21b2b200101a6080860069ac01034c011cee00000218000181b0000060160001805801891821800c34c21800c02c018b30062cc000064d60860030d30086006cac000304035800008b3000000002180b00301600616c000602c00604c1ac00c0cd80302658c00c0698000c0d80d303602c00606c1ac000188980181b0160003036006f4c00c0d843000031a610c000c010c000c0d81180365610c01810c01b2b0030e4719608c0180580304600c717804602c00c05801811800606c008caa8101ac0d800010c06c38dc00004000010c1006086000301b00611604c0181b08603600c010d608606c02c0d81181b01303602180b003036006021803022cc0d8b3000b0060045800160060261ac0580180b00458000c22c0181300303600c0d801816600c7ac000c2180181b01600c80c000180116000186b003001b00608b0000601600c0d8430000606c0180b03602c06c00606c0180b0360ec0d802c06c0183b03622c06c0181b1667ac0186180000c0580301600c80c00602c00601600602c0180b00600130360161c3e06d15800601600602c22c61a2b00181300608b001805803008b01600602c00c0d811604ce1745602c0181b00301606c0580317618686c30e61832c61803032c00601864362ec86d02600604c01822c01835a1b00180b00180b00602d0d82ed43630d0d8cb061819630c00c06c003036030d0d8c30d622c0180d8359b8e6bf80181300302618611630cdbf35dcd6f00181300608b00306181b008b06ce67f81311680360d603600c308b01ac00604c01822c00c0c304581180d604c45801ac0458358131c1c35811600c36f81306b03611605b006022c00c45802ec06c70382d81300604c01803600603600606c018063781b006175e10c0060b600c116006036006011617637fc16c0980302600c01b1166ff80181b00301b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := rdLv WT 10 64 0x30480688085d8e1201a2021863848060808618e120040420fe18e12002648086182018818e4ea120040c6cc12006206318b026d82400c40c70c100c40c609dd8e100c40c609e18e100c40c7285384801031ba98e120040c70c7090020630430c1201a310b4c29c240085a5d82400c18cb4bb1c27760311d8e13c30188ec7090074e6243848018897dd8e100c45deec709de80c4760cd100c404eea19ae1200476384031054827863840ec0620a986384031054ca18e1580620a986090031054845860900d1882a614e12004152ec7090020a90430c19a2400c2a5d8e1200622198609003110bbb048292620237609002071046ec1200624a08dd82400c4612ec160c40472765b062023660ad831011bb0480a382023760918310118fd8609183109a823860906202307e16602bb0483101183f8509002023e3a850400808dd420101183165082780808d94201011c9942b00808d9424033202365091820236509040460fd94240015823650900a02365090025011bb050400808dd4c100808e4ea60ac020237
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2250 498 0 0x14000d410c00b500610d00610c0d9dbe093b8cb0d6003051800c02c018130030a301b0020d604d292ba41ea0403580002197e00008606c00434d6000043485c00c0584300301b006435a41e10ca181b123747fc35800c0b600300b00604c00c16c08c0083587670269178018130d6913800c0981aca41e2cd44a021ac021a00c02180302194300308614300301ac0218018a519600180588fb8431a662c21983e000400610c006221ca18006023de1ac0191e72160068ef8218a18003006c000c21800d13f086000311600c0980181b00606c0180d31000603580181b000311600c0980181b00606c00c0d80303662c400060d600606c42c4581b006042181b11d700600d6006021800c0430030660019eb0000c010c46fc0018003580188b00604c00c35843000311600c3580181b00606c00c04311b7000602180181b200318600180b6235e00c03580181b221ac019eb001c5b00003716000c820d6803006b0030010c00c021914700610c00c1ad1870030d606c09a2fe06c1ad1770018358030d604d16f0360d68b381b02600c0d843457c0d9137010c036a026aaaa943086451c01843003181ca1a00650c0430032861ac42c35a25e08650c00c0d80181b0000c10c4100650c06b116281b00606c1ac858221e80323b00000603602606c05800c0d8218000c04c0191d80060360ec0062cc000610c1d8011074000c0d80180d8030430016003036000180980323b000c0360030360000c01b01600c00d800191d8000181b01303602c00606c10c0d811883f800cdcc00c16c01b73000190b6e60031a600c00b5806c00c0ac0180083b9f0e00088b869806c0180a303628c0d8698031460003d5c0034c000c069883787af803001a600314600606c5187ab80300d30030d30200c6980060360c58043000181b411c08600c6996b08600c0da07e08600c0980308692c05a4b208c0981b409a4b08603604c05800213e00c81bbbb03d3c0030161cde0018d303600c5cc11801aeec0182181b00303608600610c00606c00000cb980304600634c0181b10d7006eac425c01bab08600c0d882b803205eeac3ffc019f7e10c00c0d81e8e000e3580184300180b003395c011d8108f2e608ec4986300312605cc00630c3cfc753801885811839e00ce4f04600c69882e604642c08c858498318046000cb9881a606c0867a3b0108701a603608ec0d86b003036000d30060360f370006981b0d60d3000608638107f2e681385b0033fdc4985b00312605cc00630c3cbc74f801885811838e00ce4704600d05cc118d30000173046000d034c0d973010bf0107741bc034c0d901f0d60067f781b0d600606c006980180d87938000d30361ac1a600c1014761a6973003469821907600c82ba0ec5cc8583b1a680ba3b086047610c0189ef0865cc218d30860ec8430030860f1f1d2e00610c0184300608600c2183b00604321006973003469a5cc69801a869a801a81a60b98d3403c218031fce7db82180309e70865cc218d3210d000c218f1700674784300308600c218030433c5c01a6b51608600c08600d24b48581a621606981b401c218130867ef81308604c2181308602610c01e1e0000d3042c34c10b026086003604303604c011d86b4c1801a1ac0a3b011010d1d80000430061660f07000010c0182047606d12600681b0476044e8c06c0868018001b2560060361dfe3a1c00c0d80308600c48c2181b401a10c01a3b44981b12606c8ec0da04c08606c01810c00c00d804303680180001b3bdc013f0e3f04301b8d606c10c0d8230003043000180d8030360ac1f1e40181b0f774158030860eef0000c058000181b00182b0460f6f00628c00605600c458000630c00c01600c32d0063cc00605600600f300006001b00300d801806c1f0e00c03628c0180036000181b000c06c0580301b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := rdLv WT 10 64 0x6384800e323b1c2060c404f0c7081d83062431c2060c49431d6060c4763856060c48638483101f8458638483101f825853852890023a9c80138ca70900271d4e820046538504008ea70804062ca7090020317538413c0465384809e023a9c201013b29c2400809dd4e120044c2ea5aae12004753840ec04653848076023a9c20124ca70900249d4e1200414eea15ee1200475385601194e122c023a9c24001991d4e1200408aea1201a2329c24034475384801012ba9c2403047538480101fba9c24004c91d4e12000ad94e12004056ea70900a329c240094763a0801198e1410023a98e100809dd4c7090020278531c2076023a98e1201d8090a63840249d4c7090024a14c70ac023a98e122c0242982403447531c2403448531c2403048531c240080fe14c709001324863840202104eec70900202104f0c7081d808085d8e1201d80808618e10080864ec7090020219431c2b008085d8e122c020218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2724 603 0 0x37e6006e73bf3000c0d800065edc1a622c698030d35ebc00cbd386981b1b3036aac6981b3d5c01800698018bcfa6fe4a9c698018058a303628c0d8d355600317974a9c699132ede76f8d3226046e7386b1161a6bb381b11634c0da1ac0d8018f580e6f80018430031eb06d7c018c31adf00606db3700642c6adc0186b001b29e06c00d85f0862ffe2d8e00ca18b300303610c00ca18201eb6d5db0f0036b5da9f07ad3d3c00d8df615d5dfd5d7c07ad24f003469c8c720fc8071e9c64750f1cf5b7ce00d35800c2194a4920038f60067ac37ce00d339a0f19d7331e635d17d7128f1ace148e00606c00610c003435803242c00d04300650c10c01c4b01eb6f9c0189180301eb6d3db071acf6a5d400d419473d69e8e319ec27a006abbbabab816bf2bce7ad247119f448bf20dc7ff1e7c63f50efc10031eb000324600d2f9a0719cf330ed23803216336e00c35993f318e801af9e10c5e1c5adcaefa50e357c00ca3f08600650c003d600c42c0183d65ecf3f00362fd847326006be380f5a4fe91f81df232e6ab801946e31b8c9876e6ddcf5a801b66e42d400da47064c92160f580986ddcf5885803351e42c00d97f17b064c7ac1ac8b710b1e5c1ad003216801832608642ca182190b000f580306b0066ddcf5a801b56e1ad400d9b70d60c9b9eb1a679b803316ec1f8d30065efc1a61ac07ac1ac0188c786b00628bc0358d30d61d783d60d69eb0d60061adaff0030d6cff80186b2161ad0030d68018000d30861ac7ac001ac61848401885803326006c9797b63fc00d83760bcc98bdbae9eb738b57abae91ba45e46bc8c39a9e0065138c5e3261d3a801a42cd43b4fec4d9771b183265290b0c3508588031a8769fc42c00d97717b064d7475a9c1ac8af10b1e3d00321606b003064c10c85a50c8590862160000c35800c1a60061ac001842c00d89834c10c1ac10c000061ac000db1885800c3580183262f600610c00ca186b00606c24200c1aca00686b350ed3fb6367dc6261a600cc938d363dc019827607c698032f5e48d32e7e1ac01969f573c1ac0188bf86b006287c0358d30d61cf80da835a00650d60061ad9f70030d680186b085801800869bcb0d610c5a5c001ac61800e599080310b00664c00d91f2f6797801b15ec0b99317a75cdd6df168f571d277489c0eb9177351cd3f158e00ca17189c64c39750034858ac4d96f659c3265290b0c35085803242c40186b006cb7b2ce1ac5ec1935cbd68701ac8a710b1e1d003216035832608642d28642c84310b000018034c00c3580000d89834c10c1ac10c0000006d8c42c001819317b00308600650c0d600c0d800e299080306b2801a1ac56c6cb7b2ce34c0199171a6793803314ec078d35fdc01979f5e5c91a65c9c358032cfeadf835803116f0d600c507806b1a61ac38f01b506b400c35a00650d60061ad0030d608580021a6f2c3584316770006b1eb81644f5a08627ac69aa84300308678f8031d9801821a06c0181b0065ffe05a006bc386b10b0d62e3e7ac218f5810ca184328600200cc988031a6001bcb00610c763803796006bb7bcb00308622ce001810c00d0d600c90b00351600ca18218035619d3af54c98d33268d34c98d33268d302fde79610d4581a606d5816810d359458d317b1a63b1dd9ae2e4b33ab6e331c50384332610c69808a77ea75ea821aa9931a664d469a8433b1c01bcb00610c400d021801a8b0d62161ac00d70f597c8fb915f08650c219430004018d30401bb300610c00d7677960060430003656006086001a1ac019216006a2c01943043006836a2aa51a678b80376600d45843003086801a010c3588586b0035c1d64f008650c2194301b50858d321634c858f0f4234c3582186b5bfd63f010c6980190b1a600642c6980190b01a608642c06d408cc986b2f61acc9834c0c980186b2f60061acc980181a62c5e00358007ac0182180303d61ad400d0d6a00686b04f58433c1c019421803242186b2b5e7ad08600608680180d6010c1eb0433d6486b010c2b5e7ac043006115708600c4ff80d602194308681b00606c01810d00301ac02181eb003256404f5a00c48c0180f5a8aa006a0f5a77f8a801aaa56bcf5a900650d0032492863d603650c4f5a0262a9deea7ac21801926f487c21814700628669b801889f0fbe187c94308652868b600c50d0032861ac42c35a08650c00e2587ac00e3187ac00c48c00c02ca8faa0e29eea6fa801a8f5912c9dde28ae9cfa006a9bba9b78f5912c90380193b400ca5911e1f5c307927600712c00c7ac000c9ac00c9180a6394a7149728ee00b006511d1387016349c00c9d800630c00c618020000c02c4e5c00601647fc00300b14d700350c340180594d7006016286800606c00c0d8020000300b14d700180589c7a800c02c018cb00603680300b200c02c01af2c00318600630c0100006016281e00300b00632c68f800601600d899006a37a80da00c02ca3780300b0061aca1a00181b0030360080000c02c01b63251bc018058a03937f500180580319600c06d006016401805803216bcb04352c755554c98d332634d43cb00300d952001a8e27086859a58eaaaa00601600c06d400c02c0184301b4ee700601600c06d006016095b80188b0266e006a99b8135099b84abd400c0d8006afcc0d84b5cd1700188b000d899006973aa5ce0d6a006d8c92e7259e4a9d400c0d800690b5f981b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := rdLv WT 10 64 0xc7090030ab76080620274c2ec103b0188165c2bb040ec0623b040ec0620c57136c103b0188ec7081d9881b5d8e10db076623b048076031062c09b60900ec06243040ec062027763840ec062027862d5103b0188ec70906206d76085680c493b1c215a031250c7080606b27638403101aca18e100c1064ec7080608249431c2076031250c70900303576384801820bb1c24015591d8e120044faec15806208d763856018823618e158c406eec70832d8c4763856018809e18eb00c493b1c2b00c49431c241880ddd82018809c22bb040ec0620457638490c0623b1c248a0311d82403462269860900d18816602bb048068c48608c3a01a312182068c493b056068c4760900d18883e18240346225d84b2c1201a3121824034adcc4860900d1886761824034622fb860900d188d0e18240346220b860900d18831604db048068c4862d11201a312182068c404eec7081a31013c3040ec1a311d8e103b068c4863840d1892863856068c4863ac031012bb048d188095d8e10c30188ec7084180c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1592 925 0 0xa2cc10b00d62161ac01ae753fc9a7934f0008600606c42c3580030d3023006b006f1b90b000301600c00d802c0060006c05800600d8000630c01800d803000d800186b0060036003002c01bcbef27802c000c06c0580303600c06c05800c06c05803036000630c80181b1795de47000c358030d600606c018a06c787de173b9e1aaf53bc9a39347000d601a65036001a622c31606a9d4e7267e4cfc0d301ac0d8698358033c5e0ec0d80b00603602c0181b21600606c61bc4e0ec3581b00601600c098018f0f86988b0d608c350ea6b93370006b02606c02c06c00c0d80181a606c00c03642c06b03604de17316d3fa66e86b010061ac0180d306b0018358018a06c501dcf0d37a99e4cbc9978006b00d300601600c04c01821a622c3581b0d1fa97e4c9c0006b02600c02c0183580181a60ef386b21601ac09803262da374c9ceef86b03644606c04c0d98b03662c68bd4b7263e4c7c42c833f02695ce42d53afe18b775c85b44e94f833f0266b795ce94b8018131c3c02c0186b775c619098c301198b04662c687d4af262e4c5c42c1ac0986b02600d6316775c85b42e1ac00c0981ac0986b02606b404c98b67dcee386b03606606c10b02606c0981b442dd7f03662c0d8c590b19e72864c3c98788581328606c3581b0143281b042c03588586b00677d49f260e4c1c0021800303600c1a600301b0000604c00318b0030360000c02c018130769c34dd970d608c335ea4792ff0006b02606c02c00c0980301b02600606981b00300d90b01ac0d809bb3eec7b34e97f886b0363b606c53abe199f521c97b92f7000d6006981b1cb036001a6a1acc58199751fc97792ef034c06b0361a60d6026eb398b65dc43581b20b03604c069832dea3792e7000358018d3042c35809babe62d9674b9c435940d83596b40432aea3392df25be001ac034c18ff0006062c000cc5800c098358030d300061a631ee0000188b1a600c69800c0d8358000c458030d600606c0181b006034c1ac63bc00180d600606c000c4580302600c0d300304600662c639c00060b600604c42d43f67634cc58430360ec10dd0700602d43700181b00602d2c708662c6981b00339fe50bc21a01606c0581b00b036a13a930869e3800c02c06c00c458018c57a81e4b5db9800c0580302d86b0261ac098d30c586b02662c09862c69b9de00c06981b00b036001a606c00c629d407259e0d300181b0060d606c359d470369ff80b086a02d3f700603602dd3f4fbc0da0169f394f3d0869036587708606c10c6998b043586f03644dc21a77e34cc583b40180b4edc00c06c0180b4b1c21aa331634c0da9d7843402c0d80b03601606d3a70869e3800c02c01823003116006306e9cb92b76e600301600c1ac0986b02634c3161ac0998b02631600660bd2b71a662c6980306981b00b03600d3036006304e9c792af069800c0d80306b0361ac0d8d331600606d81f4abc00cc0ba5ae1a6aac0060d3603d2cf000634c0181b1cef0060d317f7000c5180181b0034c018d3008031a60860061162fde001843000182180000c858030d600606c0181b006034c1ac5f9c00180d600606c000c4580302600c0d30030d303600662c5f7c000314600604c2d80310b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := rdLv WT 10 64 0x60906202106eecb00c4042095d82186031010bb0420c06202176081831010ca196060c4042ec1581831010c30480a20c1010c30483101083f04b0c155b0188085d82782031010bb048222620217609002226202186090010e4042ec120066b6085d82400d2f410bb040337f22e77609001764042ec1200695e085d82400d32410bb04f1c06230b7609069c64042ec11034008085d820185c924ec158061724760905fcc2e48ec123061724760906172407eec12006172433b0c1200617248970c120c2e480841fc30480a2020217609003124a821860900310ef8bd86090031df396ec100c69c9271200620217f2ec1200617244ef0c1200634e9ddd824027f98808618e100c44deec70aae80c4763848023731218e1200665eec709003225763840310b5bb1c25860311d8e1200524c486384801038bb1c2400c3c5d8e1200624aec7090031db76384801911bb0403101385970aec100c404eec100c404e315c4db04031013bb1c2018398277638403103982786384030ab04eec70806156404f0c12006202718b026d82400c404f0c7090030737
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1637 976 0 0x4096f81aca06c025be06b036001a600b00301600301b00602c0d80b01b00181b00602c0d8d300634c00030358002c00c05800181b00602c0d80b01b00181b00602c0061a6000301600c0585b006216000b00602c0180b00602c01802c0180b00301600c01600c0580301a600607af80d33e6e02c0d8d981b07c9c6980b00034d2a703614606c01869a54e00c058031a600b03602c8031f1f08600c699dbe08c35802c0003016000606c0180b03602c06c00606c0180b000030002c0180b00602c0180b00600b00602c0000c000b00602c0180b00602c01802c0180b00301600c02c0180b00602c0180d800b0000c02c000606c0000180b000303600c0581b01603600303600c0581b0058000601600c001600c0580301600c0580300580301600000df2f0160000190b000602633600c0d800003216000606c04c66c06c00606c0186b0000c08600181ac04c01843023001810c0000680b0000030d600303601ac00634c06c0181ac0000c35800606c00603600606b000002c0180580182d8058130d6016066c0581303602c66c058d307c9c05834c0001606c00581b01622c0d803000b0361ac00b00018898001600c48c0180b006101634c00c10c44c1001600603602c00c2180b22600d32260d30430031a644c10c00c0d8030d301b06640581b402c0d84219dbe06c0000d45800606c0067a60030160086000181b001bdee02c018058a301600d01802c61800581460005803581b00b02686b001580160ac0582b0160ac0582b00582b0160ac000b11fe10c005800c0d6003405800c0580180b01b000602300331600c7ac0126700302606c0190b00311600c098000622c0186b00303600c0d80301a600c7ac00180d600606c1daf6fbcce00606c00c219eb01ed700600d60060218031eb0006004312300181b000311600c0980181b00606c00c0d8e7b8031eb0000ca180181b000303600662c018f58000632c00c0986b00642c00c45803026000190b0061ac00c0d80303600c0698031eb000603580181b0761e606c00c1180181b3d600073fc0030360003dce00c06b00606c00c0430063d6000c0086246003036000622c0181300303600c0d80181b1d570063d60001943003036001622c0581300b03602c0d805808602c7ac001602601606c002c4580b02601606c0581b00b03602c0d98b0163d6000594300b03602c15800b00600b00301600c186000c05803016000c0580301600c05803016000601e60200c3580188b00604c0d80318600622c018130060c300580300580180b1ec77a5c000602c0180b000602c0180b00602c0180b0003046208030d600622c01813036400debf7a3ca30c04662c1198b1b2f545c9b3936710b2471c09a90b40dbc7e761c316f4390b6c9d25f238e04c76700302639f805803036f439461808cc5823316363ea87935f26be2160d604c3581301ac62cf4390b6c5c358018130d604c358130d680303379fc0180b00602c06c018098018358130360cde7703606606c10b02606c0981b78fc42dd8703662c0d8c590b1aef2864d5c9ab88581328606c3581b0143) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := rdLv WT 10 64 0x6090031059bb0480033310c6c31f68900311d824001985b3121880189c04aec8200620257532c031012bb04806662025762011200623b0480188635d4c10c30188ea6084180c47620183138ec1201831390c82018311d828201831214c1030624a14cb030623a982b030624304801881add8240306206b8609000b6623b0480602d9890a6090144047530480a20c12182400c407fc860a0801880fe14c120c407e0961824004c989c860a08009931218201815c9982400c0ae4ec15e2400c0add82b00c0ad982400c0ac12bb048060c0add82400c38415bb1298900302b760806202b93b0480188385d894c480188ec100d493305601a8cc12006a025760900c1a8ec100c40425add82586031010bb048014931010c3048018788217609003125042ec120063b6085d82400c88c10bb0401764043276080606a0864ec100c406a08650c100c10410c9d82018209010ca182400c0d410bb04801820821760ac6202106eec1065b188085d82207601010bb2c031010c9d82b00c404328
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2247 1002 0 0x5006107600606c02c0d9ab07606c04c0d92303b03600580180d82181b0160ec0181b07606c798d5800606c000c4580302600606c0181b003003b000303600c10c0184300303600c0d9ab03b0360ec00c2181b7f9d000c06c00301b00608600066ac00181b000603600c0d80b0030363fbe800300b00610c00019ab1dde0200c0000d907f8030001b000b00301628c01800d80300b00602c000301b00606c002c200c0d80301600c1d801845801810c02c0000c48c1d80030430000622c0181300303600c0d802c0181b00606cd58003036000601600c2180181b0000c10c00180d80308b02600c0d9ab000606c10c00200c006c0180580180000d800160060d600c006c018058030160000311600c09880318600c02c00301e600c02c0c30000c05803016fdb80300030c0580300b0036766ac0038566ac503601d821c83831e0a700610c0d88b07708cd5a206cd5c2303600606e218059ab03600c0d8030360062938467c79f4e2932c3803e0070066ae11821c2335610e0bf827c4581b000c0581b003356a4d38703600c059608720470060161e600c058037ebc88b09b30000006e0571c3809c0d8e1806c00c01b00f8701a6fff8a33660000da36681b1b3206d03f901f80300b01b1a69bf80301600c5181b2a6ad0034d5a00681b813c10c059ab01b00301b0130366ac0d802c00c0581b0430369ab4019efe35606ca00606e01f0430166ac0d81d81b0130360069ab00303700b80b03680304303610c0da9ab00610c1d801affb81b040001815800303600606c00033cb006056006a2c00605600c59803501b100605600c05bfce04c0d80980d804cfefa4ddc7bb81b00606ca22c03628c06c459dce06c1181b04606c08c0d81181b0460064dbc0d810192ec018a30037ebc003dbc3830172ec40602cfd380181461ac0580180b00601600c0d63ec28c6180b00321ac61a86b00601600606c018014606b00602c01851801ac01805806c00c0a30035906630c218001a030061ac01800a3000180b00602c19801843000c06b01600d018000518003580018028c000000d602c00c058030a300606c0580181b0031460010c0030114600610c001820a303608606c00c0d80300b006028c0d80187b380002183321ac010c0180580300d606c2180d83301600602df8f006010c01810c0040180d600c0d80180218000c05806600c01460d628c3580301604d2ec018358018c3028c0580180b01310b0161acfcb80185180d86b01600602c00c0d801864358021819a00c10c01810c1980181b00b03608606c04c0d84301b06602c00c0d80182181981b000311600c0980181b00606c00c00021800c08600610c19901830c018011630c40600060000004580301600c02c06c00022c04c6ec001b116000001b0dd800180000000036003001b00301b003000d801891801801b00611604c0180d8003006cd581b116006c0180003600606cd5800c058030160000d8000c000b00602c01802c0180b000c02c0000c05800181b00602c0d80b01b00181b00602c00c1d81b00581b01600006000580301600c0580301600c01600c0580000601600c48c00606c00303600c0581b01603600303600c05800158002c0d81301606c0580d82b00b03604c05800158002c0d81301606c0580d82b00b0360ac0581b000642cd7f000666c0188b0006042c01813006085931f02666c85a57f81b22303602666c06ccd90b4c7ca04df570cd8fb7821604cd772bfc7170060d9deff02602c0180b006fb7842c98b81333642c1ac619098c301333604666c85a62e04c1ac0986b19b0fb7821604c06b01600c058098358134fab99b042c98781333642c2b642c0d81981b01303602633603666c85a61e06cad86b03642c35809838043281b01303602606c043260e0fa7812f700d606c76c0d804bdc0d606c00034ccd804bbc01a60d606c72c0d8069812ef03581b0006034c0181ac00303600301b003035800d303581b20b01b0161161ac0580d325ce06b03600634c042c3581b01604c0d80b03604df4f3361ad2e701600c0980b00602c0180b006806b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := rdLv WT 10 64 0x508062524ea15806251d42400c4a025850900c1894812006a02b65090031029ba87b8900311d42400c417eec120062105e43048018846f90c1089400c4e43048226031390c10e70189c7609039c0627218211603138ec108b400c4e430480081311d8240040989c86090eac06272182400c67c9c860a0031023bb050400c408f0c1402a80c4760a080aa0312182820062105860a08018871e182400c431eec141000b66243050400c42370c14044a006243050400c419f0c141044c06243040b40623304031021b30403125c760a003124ec1780623305e01892753040176493a9820181ac9d4c100c1064ec1200624b90c1410031250c17900311d4c12002ec8ea609003041762cb1200623b1698900311d82b00c4e3b050b00c47608062039660ac03101cba982b1880ddd4c1065b188ea60881d8047609160189c860a08b00c48532c03124ea60ac031250c1200620397530483101bba9822068011d8200333124ec15800ccc47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2606 1062 0 0x20340d809ab8e24c09c99e80c0980181336bc00c093026dec02ce02602c35a4bf92dc09a46700609302302642c04d2cc04c05880c0981b00009937606c09800d835ab7e01b03581b00606b00300036bcc02be03581b92bc00c000d86b01606d14c018206c10c02c01c94e01600d06606c77b809821809803481b3edc808604c218135c60abc93f22bc88e10e43f204c21c1b406b0360015af0002181309580130008604e4984325620000021891843066115a809aa036ab1e7d7a8ac9580302600c343895812f0064ac2180184300d80981b490fc2180b401c5b00680b095843000184304000c858030260061ac0181b4018130030362400610c00e2d800180b00184300324600c09803046f92b01600d29a24c0d8930364a640362b0e021806c21806c0010c0d801a1ac06c42c03602602e3580303608602c0d92300360066ac1181b0466ad00608c0d823036402c611700602d2a604d01b00606c0980341181b04680d8038f5c0d80839c000c1ac00188b8f9c01c78e036000c0d83581b0d600e3e703604c041be0a006216000c0dc7ce00e3bf023000c04d1db8034a98130368019ab8f3e2c787bc00303601603600603602606c00d35600301606c337a10c0d8430360064d5a80181b0066ac0182303608cd5801835a06c000310b000b003835c1191af82afe000c6180060168c5c00c098030166ec01a06d1bb80b006a04c01a37755dc618030166ec0d80b1334000c1ac000c05a0300688b46ee02c00e0cf03646aea0ab780030360058018058030d600606c35a00301680c09aaace06c05803023036006549c0d80180b1ab00303602c0181181b0032aae06c00c058d580b03fdf1938000180d80308b02600c0d9ab000606c10c0d9ab5000c0583b036aa7a00c058030232a8e06c0180b480181b01600c0980b00340d803204d087a54fc0d8030167cfa4cc86b54dc59800602c1981b01600c08c0d80b00340d8032a9781b00602c001805803000105ad0dd8000c0580301600c0580301600c02c6cb80192022c0580180b000c0058d1018001816301600c02c018358030d600c00d80b00301600c02c018058c0580180b40d90d606c10638217f895e23700310b000680d80060260d600cdda000310b000b00382fc0d90238298e000c61800601600c3580181300602c01c2ee06c0181b00311600c0980b007127c45e406200c858080c00c0da40621e600d05b91e6a203000180b00602cf9700602c01a02c018058d8f003294618cce1e630c0580180b40630c042c0196300303601e621601e6feba030c0980301604c0590b216f18600c0f318602c00d11f8889c186000307980305608c0186000187980300c3000c0980302b00318600c18624468c32230079823030c0d810b52dc3cd44600061a88c0061813006c1861213461909803cc1180c30216a57879bfae84c000c3509800c30261ac3cc061c2fe54e21702606c04c019bb42ee04c00ca5381b00602c0d80181301600c99c41e80c61808580d80181b21600c3216f001830c0981b406000f310b03602c0180b00602c0180b0f3086800618000302600305604c0061e600c1582300181b003036000061e600302b0062cc018132fb3bb6e9418601ac030c358000b30360527c0430186002cc00c10c0002c0188b006003600c000d80006000d8018218000180b11600c0980181b00606c00c03cc000180580308600606cdd8217f414f0dfc34e00060d6000d01a00d01b000606c1ac00060d6000602c01c2ee22c0188b00303600c0d80b003827c0d901fc36f0cf8292e000c0d801600601600c3580181b1bb0034006e10700382be0974376000301600c1ac0180b0d602c0186b003003632c0580319606b00dd80188b501b40580180b0360d606cdd803602c3590b38435e432e036000001ac0d96b0031160060000d88eda06c76c0da76c0084dc00d8148701ac00000001b11cb40d8e580006d396000363cc003601ad47f03601ac00001b00018006c0001800d80181b006001b0060358030006c019bb85fe15f43581b08b03680c35c2ee22c00c0d80301604c00d0abaa3b81b01600c0980000003604c00d81ac000018604c00c0d830c0d86b482d03641606e16700303600c02d09b8f30361ad46f01600c3581b400c4580300b00602c0181b0d66ec01b0161ac06d003001b000000d606c4580181300d88b0266ec00c006c003597d1dd6f4a06cb5a002006c0a3383580000000d8000c00360000c006c003006c00c1ac018003600d018f304601608c00c08c0585cd09790238018f32e600301600c0b61ac0986b0261761e606c001e66ec0363cc00dc1fe00c001a6849c00e03f006c00c34c0180001b) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := rdLv WT 10 64 0x50ac031012ba84806662025752011200623a8480188635d421860311942186031012ba8420c062328420c062025750900202508aea12006215f04b0a40306271d42403062721504030623a85040306242840c1880c5d4209e0c188ea10306249d56060c4650ac0c188ea12006206b750900c1881ae1424002d988ea120180b66242848c188095d42405101194240510608ea120183107ec2848060c426b0a12006203fe42850400c407f0a120c407e095d424004c989c850a08009931214201815c9942400c0ae4ea15e2400c0add42b00c0ad8480033302b650900302b04aea12018302b750900302b07eea120061c20add494c4801815ba84031015c9d42400c41c2ea4a62400c471410035194201a926509003524ea12006a0a7750af12006a3a85601a8ca122c0351d42400d404aea12018351d42400d407eea1200264d475090035029ba87b8900351d42400d4262ea124f400d47509003505fba84800d7a30a08018947
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 3203 1186 0 0x634c00606d4af8030698030698bfb801600602c00c2580181b016000c2e634c018d30f2700186b0030360d6104018d3100634c10c0183b003113000602e83700610c00c218058000189183b1e3e00000642c018130030d600c0d8019d581b0033560030860064ac000c05935b80393dc21801813016000018016000c3581b00621604c00cd580181b001843003026086000d01ac0d90b0001a6035806c0bf3800d3004d5e00001ac0180b00061a600c0d800c0d801869800b00301600612c02c000642c698031a654fe0030d600606c1ac0018208580186b00173008c6182165f7c00c02e6085a82f0b60073538130b600604c0858130b604604c8580b04fe00c058001834c00608c00c44c00180b00602c00c2d803173016000c0d30065cca9dc00642c00c0982d804018d3001843003a27de58018430006234c01932600678bbcb007537821800c218006bf7bb300604300303600610c02c0181b204c00c218d580066ad9da13eeec19dd2af48f8031ab67613b9aba8fc69940d80770ad51821d47f50fd3fe00d9dafae00c058031a65cc1d81b086a8fc6ad0d340d9d581b0030374db8019ab03600c218030860066aca4d425dd58a4cb0e94fa45c01934b9ab939c10d4984de9aba85e9f72e634c53ce00c0d8019ab526be784383600c058039a3c6ac118018233560066ac08c00c799a5af8e8479730062e600c85b4b0174a3d21e00c058d583186b0261ac09b4b099c699405cc098d5973201a606c00c0d9ab003356034c0d80181b17bf421c01a602e93fa41c0180b1ab0530d606c3581b0ab504600608e9df003a67c08c00c799b9af4e83f9730062e600c85b7301749bd1fe00d413cd0e0b61ac0986b026dcc25f4b98698005cd0001a60374d78e1d2ee0295f1a606c0107700147b8d3503e12c0d84b99fc00d804b03612c0d86981b15634c0da366a34cb98d30374af80301a74eb801d32e034c0d80181b02f3ebcb820de00d3017497d1de00d40bccee12c0d84b0361ac0d86b03615646ad4eec00cd5c0deaf1e833bbb006776212b9aba5bc2180180d80981b35606c01606c803086a69c0982181353574b7803417da39cd581b00606c218d5a8019aba5bc0ec0d80981b00335701babc3a0aeeac019d58030874b380b25680301635610c09843026849ea6ac0183b003413da37c21c1b0100634c00c10c44c005800c2180580030431e2e08401a64c00d1a699300346981b00192b00608600d35800cbd8031a61e584300351606984365600c51740784300699be4df08600c54784332610c698218031010d5528d341b28b08600610cf17006ecca2d00341a632634c086007403ccce0a35c21d18e06d047208604c10c6997304340da07e40984b7821b457aefe81b81b02606c04c06c04d453a06d77702640be65703600604d4898d32260d301b0d35d9e7ff993c0430ab1a644c69844c034c3c3c844c0d35d7c0d82303604603604606c1180181b5d5c1181b991c0285f40616c00e82740605cdc409c383016933d01cfee00602d86b0172ec70602c10191b03598305b236d6c0590064359446c00c0d600c1ac3061ac8d85b0d630c1ad72f00602c0180b3061ac09801ad0180191b0d60c182191b086111b01ac83323610c000340600c35800c03060000c0580983300308600c05826ec00d680c1ac285737612e83f003a07e81700d619605c9c0101f01ac059bb000003580b4c187b30687b506e0021920ecc183b0f62460b8f8080b800862cc000000002180803106200c0860073ff843000602c01810c0180b000306b00648d8018430f07003008606600c1ab4a1cc08600c10cd58019ab0430d62361ac00c598b83a01e0043016a00c059ab0008646c3591b0d6202186b0362dfe803808604c02ac00c8d8ab0032360860d6002180cc86b0430662dde086019803580430160cc80324c706604300604340180cc00100600d60060086200c043000602c03300181984300602c16c618b6f85b0d624cf4060d600c54380b6e0c02fe0d602c04e7b700305b0230d61860d600c858358406141ac8d86b204c06643582183316cf04324c706608600c08606605bc0181980181304303602606c02180b06600e2d80306602c00c10c0cc098000190b006035803036006021801c9b0060218003016006043001810c00c2183301600c48d3abce6e4e1f377a8acd8e4d2f347a006b32bb32382d7eb5b8175803256803ffc2eb01731fcc6e979c0193308728f8b3700696dd2d3a59f24cd6580b4ade00c0582080c49801cd0e30c0b4787fb86f602d267a0398be6274b9e00c093026dec05a56700602c101813377373cdbe093026c0c44404c840600c9b9e6df012606c04d68700602c0180b12604c358001340600604c0d812603604c918404c0592b0804c001801b000602c0181b016400c48c0019bb0036001803600648c20001a0301300180930000602c0180098058030406ec0da039b9e6df06ec0dcd7e00d33fccee4806c0b3f810fef0bcc06b987c00c000db1b016957c0180b26ec00c0da8130030266ec00c0d81300101b74600d835acee00c0580301600c9181b01681b0060360d60001b10100606c00606c00e64f746000c05821cc2e016400c48c006206c0190260066ac3bfc00648c00c099006246ad280d80181b3560066ac03602606c00c0d971ac9e7f3ba3171803246b8c05a803021cc1f2dfcb2ee8e587204d4dcaae90d02606c099001b01358fcfdf036013086000d80181303600604c0360004cf1a24c0d893036024c00c0d893003001b06b58bc0d80358001b12456a026a81b160f3f5d85a2b25600c098034b1e25694fc0192b45648c01a2b006086806c04c80dcb0e48c05b0b200d0160032460b37040401813100606d00604c00c0d890019231617000301600c9580325600c4b5e4ac058034b681303604c01b013581c0d8358801b129b804c00c0d813003000d80099fb40980181b02600606c0981b02600036026aff80301600c06c0986b0002694d12606c4981b253201b2fb57dc06c10c8000d80304303600ca100d80980b3f3c0181b00648c05806c101f303681300340d83e606c019001b12c2e00c0099f9e00c09803409c933e620412b006c09891813033943e507593fe4e715e7577c5d606c998fbf5d66db801933210c00c239c407868f24cd7580b26600613348de00c9984300610c01a44f1334330064cc) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := rdLv WT 10 64 0x2840310a08317508062ea4062ea1201680c4753df1200623a84031021b28413c062043753ef104f0188e209e031018b2848018810dd4fbc480188ea100c4971d42800c493a85e0188ca17806249d42018811d94200bb2499420181ac994201880d64ea100c1064ca100c104927509003125c850a080189285082780c493a85e400c4750900176465090030356509003041650806203114eea100c490a7752cb1200623a9698900311d42bc413c0623a8560189c750a160188ea100c4072ca15806203975082a80c4650ac62037650832d8c4650881d8046509160189c850a08b00c4850ac031018baac03124ca15806249d42bc560188ea1200620397509062037650881a00461410006662388278019988ca100199892750ac0066623a84801882cdd424001998863614fb4480188ea12000cc2d9890a12000ccc468b0a400c4e02575410031012ba8403101882575082780c404aea100c4902575580620256
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 3675 1366 0 0x36026ddb8930260cc2d9c4980c1c09819801813400c24c08c0990b0801303640980d8030c6ebc318358018130d600604c3581181300d60260d604c0bfc035902618c0026037621604c00c099bb0d600606c04c00c21604c1bb00a05cc618dcf8042c05c5b40180b2e642c6ec8f710b1f1c2181308604c8585ee0000642c018130030d600c0d80302600602e60000c0580184300302602c01801593a031a6007513a038b7c4dc3887780301600d01604060d600c2a9c358d30d61efa02c177803016040610d350164019486b44061ac0181b006006986b03636fe034c35901800d680c00c8580d80181a6092406b0360000c35a030061ac01800d30000602c00c0358058030000dbb800d3000000d6042c0986b21601a604c06b0013010180303600c00d30d606c6d9c06986b203001ac8580181303581b080c00c034c0d600e2d80340592b20358130000321600c06b00606c018034c000180b00300d60160543e0d33800c00b0062bbf016b55ed07000d02300318600321600604c1ac019bb400ac7c01d42e08ca67c1a5f00190b00396600180b275700728786b00302602d6f7ad7f001d76e1ac0186b00321600c0980b0076a7d9fe406200c42c4060061ad0ac5d01973006a83c973501c51e2695c40180b0076b380b439c0180b00680b0203375c00ca9f5551a7c5cc3d740582e700602d01a02680c00c3580b98c310b693c30c0180b990b203a23d0d604c35ce8e81321616f80302600c575e42c0182e645abe2d27b43cb39ecdf10b000c01731860859a470032e608580b040604cdcf00309302302642c0582d700602d018859bb000042c04c003005cc6182160063630032e6085813a25e7cf0039d3c099b8e00612604604c058e20ae9c00085809a446802e630c0d1790b0265cc10b026a4473a39167e12604604c858809a0ae7c05cc02cd721604c0d809b44e24c09cf8e44636fc59f84981181321602bf009a00604c71f00309302302642c204098036166b8013484d005cc6181a1f21604cb98216a23c358130d68130d604c358130d604604c220858130d617300166b90b0c31a170b60d600604c358018130d604604c8580b1c06b0261ac0986b0261ac0986b02302642c056e040986b02616c08013aefda0f01600ecafb23c3580980303604cddd76e04c00c35b40e04c61ce6f66780303600604c05803b29ec77013406006034c1186b03633fe034c359018035a0300321603600606986b165b88580bb27c0d90b01ac0da03404c3580181b10b02610190b2baf001842c0986b40600173186216cf7861810b01600c058030165cc85901908604c2192b40991de0f7e42c2af000c10574e005cc0230360858018430069ac02162e6085813a1dc35801ce5e04c3580181300d604604c2181300610c04d033410573e002e610b00d819e721604c0b9821604d000000958aa42c06b10b00d600010c118b3033be00008000010c04c34c001801600c06c00061a6046003580337642c000c00b000c10b0d6000c34c08c006b0075cb90b0000306b00606c8580301ac0181b0060034c000180b271f00606c218018130160000c8580302600642c018130030d600c0d80180b9800030164e2e00c0984300302602c000602680c0186b00600d30000602c00c3580181b01600cdd80aefd4ffd7ef5ef833ae00b003002c001a03401a03600606c0061ac00c0d835802c57580e003aedc858032160061ac0181b561e00e9f7036532f5f7d7ae0ce7800c35801c53002c00c059387803941c3580181b01600c1037634eab7003a81e9ef3770ef899c710df00602c01a02e8673761ac06ec35803152e1ac6983cf40a7c06b0dd80190b50d3405a0075ff906b4dda00c0d80315c3857ce579e1a61ac0d8cdf92bc7034c06b1bb006b01b37600642c00c0d3006c00d606c0dd835a030000d301ac036066dc006980d602c0dd800006b00602d1db5056ae0d606c0ccf8004e0e00006b00001a603580368e5a00069a03581b2e60d30d60360665c1a600026ff01ac0d80d30001ac0d800606c06b003189882b4700001a60004dee001ac018001b3775dfd6feeed98f01600c0d88580340606d5db90b0030375c780302600606eb67756cc386b03602c01cdde6ec00c35813069ab5f0d62e61ac1186b03632fe216569e06986b1bb006b01b37600642c00c0d3003581b0034c06b00d800d3004dce0001ac0858130d642c34c0010b035809a416d70e006034d5ab86b1730d608c3581b032decb38216568e069936f80035a00642c0d30d6110b01681b21603581b0040186b00600d306b0001600602c00c3580181b01600c9bb00606c0183581b400c034c3581b195f01a60358dd803580d90b00302606b21604cdd8018069803600aa8101ac06c0cab80136b80001ac000034c06b006c0030360358018430069ac40800000d30009b3c00d600c218030003607758fd61e869a06eaaf0063ab0360060760060ec0d80308600c1d8018ca3b27e27b302d0d775627b8762bb0431334f614ba0554e006980daae707756f81a60ec0d8918326e0219e006981b00d305303614c00d805303b0361a606c558d303680d04600608c00c08eb07299f0031e66d6c8fa18e5cc018b987980305cc05d0be80c2d90186b0261ac09b6b0a3d4061731a60017326ec1a606cb98d303600606ea9f006034c06eaff003a65c1a606c00c0d8c8b885f81a6036034c05d0ae6ec258dd86b0361ac0d8558076a00c211f590742dc1d8030428707600606cd583b03602606c9181d81b0018430160ec01c5b0060ec04c10c83b00180ba13dd58d32e635606c21800610c0000c858030260061ac0181b003003b003936001843000602c00c218030860064ac0181301600d03b776006857aeac21c0ba11c85381b04302608694c10e058007457bbb00180160031a606c00301b00182180019ab1e9e000610c00061a600c0d955780375600c0d801d14eeac00180b26c700727f84300b000066ac7a380003046000301600618c02c01869a00cb980188980061730f3f00190b0030260d600c12e6000c698030d300606caa9c018d300606c00c34c00180b0030a6016000c04698030d30f3700186b0030360d6000608c000602c00c2d805800c6980300b980061730f2f00190b0030260d600c200aa7c069806c00069a83f09600735f81b001a602c018ab00602c003173295f2a87069803036096) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := rdLv WT 10 64 0x182413fc188096182460c426a096182400c426a2f6182405101884d6182413f0189abb04827e0c189ac3048061cb9890c120d59880fdd82400439880fe182400c40e20fe18241880fc1285980aec120c407e09618241880fc129c1840ac120c407e09618241880fc128458609038cc407eec120719880fc12c3048009910e6243048009931038c080606a1764c20182085d93090030410bac20188176429dc563102e83761065b188175ac03102ec985601881764e2bc560188175c483102e8376100c40bb204af6018817412b0ac03102e825710c301881758430c06205d04ae210603102eb084180c40ba095c40c1881764f6060c40bac2b0306205d712306205d04ae241881741f82575087380c465087380c4e3a8481ce031390a108b0188ca108b0189c750845a00627214240040988ea1200204c4e428480188d5f90a1200633e4e40a080189c750a0031023ba850400c408f0a1402a80c4750a080aa0312142400c431eea141000b662428528a08011d428200620cf850a080188d5614205a031194205a031018ba9ef880620317
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2113 1496 0 0x51810c06c04300606c146384311606c08601b421801b24bf84303600301600c09d17e00604c79803607603690d10f400d8f300d80b00d805910f03690c0d80303602d21a20e03602c0d80300d88b01b14603622c00d88b03628c45806d44f8d30ebf22634c1181b08b03644c01ce73afc698218d322601a63afc898d301b01600c0d8f180d80301606c0f308581180d813000061801b216186001b04601b006180079842c023026000006190b018604c3583cc00006180d606c000218013000000166006c0218b3010c09803006c35803006c0018060de30d83380358000000d806b000000000363cc03600d600000000000d806b000000000006c358006c61800d801303606b00183381b0f301b01ac0980301600c0000d80b00602c1ac00d80b00301601b01ac06c02c200c0d80300036001803600068006b0000001b00d600000000d80303600616c00606c01801e600180983580030000000000d300360f3305f036001806c000c036c17c01806c003006c000c1e606c0181b000601b000c30c0000360018000000000361ac00d801800d801806c00c03630c0d803036000c001b06180301b00f3008c00180b00602c0180b00602c0061803604c05801800580301600c0580301600c858c300b00602c00601b00606c00c3cc2d8030f3003006c018f3000c04c16c00301b00300d800301600c0b61ac0986b02602c0180b0065cc7980d800f300060be0000d3000000006c69801b0f301bc17c0180006c00c0d300180b00602c00001b1a606c40181b03cc218000c06c0063cc001b1a60360f3001b1e60d31e600d81bb01ac0d90b000069801b038ce0034c06b01606ec000035803002a67072bc016006005800321781b803c05c06c00c0d800c3580181b06b394e02cc0dc018130361ac01018858130030d6005cc0231860859c5f00300b9821602c10181337bc00c09810b09302302642c05832f00602c0152f8393e00301600c280b00061af0370078078118018c300190b003026bfdce4b803016a06d00318604d7f796ffd8be3560066ac00cd581b00308606c04c0d8019ab8f7efff715d0ff77600ceec0184340581b40180b1ab1adddd84302610c09a1938019ab723c0180b5fdea00606d5c7f00602c0193303604c0d813003086e3b80301600c35a2cc2181300547e37ce001c7b001805800c2182000c9980159f803a95c1197c38389e0032165eee00180b27af4a5f7a7801813016b7bc01a6ec01a1ad7cb80b28035f2ee238131873d3d99e6ec0d80b28058ae00d40600d216be5d59b803a93c0d97bfa8387e0030d65ede00580180b279f00729386b00303602c801d71e80c09aeadc370d606c05a7970000e8b7756000c00b000061ac0d80310b0260066ac00e35800c218018130432800e9e707606dc1fa63ef5f00602d3bf8000c7ac00e3d80184300100630c40181b565e401d48e06c49d9c019334018b300303686b701c218b3947c0066d383302602c01813036dff8130364cc00653fa2b08602c0180037610b06ecb9d59e00d51bd45e54b9a6ee2f71378e003405a00c05a1ee00c0580340580dd9bce006557aa8d5e2e61f3a02c18b8030161bb0030d60502e630c6efc21602d40180b2e642c6ec358130d604c85861e6ec8580302600c42c0980305cc1757aea7216000600b9800030160061ac00c0980b0032166ec0190b001813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := rdLv WT 10 64 0x182106031022bb0401c66249d82b0071988ecb0071988095d8218601c6623b0420c038cc4760900310af8458609001c66215f86084180c4316ec120062be62ddf8890031012bb0403143249d82018a19240961821060314323b0420c06286404b0c1200628698dd82403021cc4860900c1881c6182403061e2ec120183125760818312416602bb040c18928658183102cbb056060c40b3015d96060c470aec15818312182060c4920786581831103bb056060c440f0c120d5e0c4760900c38531212bb040c189284aecb030623a5760ac0c1890c1201831188c30583124095d96c188095982b60c404aec10c3c188095d82107831012bb048c0e3311d82460c42be096182460c50c8096182060c417b28658183105ebb056060c417b0c12306172417b0c105101892760ac1440623b0480a20311a4c3041441831250cb051060c4760ac14418312182405106082f6182060c42e32860918310b88258609183107e8258609003105e8fd860901440620fd86090031711faec1201831711fb0c1201855a6243044fc06249d8227e0c18928
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1337 1553 0 0x30d30031132a77000c2d80318b000c0d300662c00604c28c0000301600c05800301600616c02c00c0586988980b0030160cd8031a6613e00c1a6000c0d800303602c0181b0060360005801801600606c34c00603602c0181b006036005801801600606c69803c27c6980000c34c000303602c0181b006036001600600580181b0030d30031130000602c0180b00602c0180b000602c0180b0030b600c66c0580180ba9bc0181b02600c0d843002c00c02c0060360030458c3186f801801b00622c00188b0003001b0000c0d800f0d703600614600c0d80303600628c04300060228c00c21803002180306b00601600c008b01600602c00308b000c0d8011600606c0980181b08b01b05b00601600c0008b01600602c003022c00303622c00c0d8130003006c00600d8031086c31c0180b03600c06c05803016c2fcd580301600c0d80b03602c0180de19e0a301b00303600c02c0180a30360060000866ac0d88b003600c0001b0030366ac00602c0180b0006c0180b03600301600c0581b4458000d9c300d80181b36600c036366185b81b0060001b1a66cd1a6006cd980180b03600c03600c059b30363cc0000d801a36634c0d9b30031466cc00366cc0d8f300606c5181b1e602c06c01801b38601b00b0366cc1581b1b30c2dc0d9b301b1a66cf0af1a600d80b03602c0d8200c0d8000cd581e600601b000316640180b03600c06c058030166ac00c058030163cc6cc00003638600d805e14e36634c0d9b30560006cd981b01606c0581b40580335602c0181b01606c0580308b0dff00658c01816b022c0062c600601600601600c0b181bc17ca57c00602c0180b00602c0180b00601600c05181b14606c0580180b000c5acb1806c7abb09f0030361460006058c000c5180181b0b5963006036001802c600628c01858c0180d80030b181161c0e00c5ac2c600c22c08031a608622600b006002c00610c0181b00610c01851843003036dcc0182301601a60060611e34c0d8d981b07c9d84b834f08f03614606c018d300634c4058030437c7c0d8000602c00cc5949b80018c585b0061ac00c0986986b00302631600c69800c0d8000034ca4bc00060d30d6006a49c0d82180180ba3fc00db98d303636606c034c0d9eae00c0069801947bbffec23c88b8611e0d314606c5181b06981b00328ef7cdc698018d343e3e10c4586b1a1e01b2c628c0d9632d601b37dcb18032c65ac0d86999b51ae10c0d86998b008600c4581b043006c02180378438430341c0d843c1fc0d80302600c05d19e00c0980308600c02c0180116006b1161ac11606c00458131461ac458a3) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := rdLv WT 10 64 0x18240043989286090031038ca182400c3c64ec12006082165c2bb04801820bb0405566249d82019b2924ec15e2400c3c5d82b00d5988ec158021cc4760ac03117cbb0560149311d82b00c40e2ec158061e2cc1580624acc15806912cc15806972cc158c406e165c2bb0563101bbb04196c6205970aec1065b188ec106531174b304924c406ecc122c010e6243048b00c40e30c158063b6cc15806446ccb00c49059760ac0312416602bb2c03124e15d82b00c494305600bb311d82b00c0d5982b00c10598201889cd982b00c44faec120c406e165c2bb0483101bbb0462481bb30440c06249d8249203124ecb222400c476090031229bb0480188fedd82400c4962ec120061e2095d82400c49412bb2c03101285970aecb00c404aecb00c404a705d82414931012bb04801a5d825760900336104ae815960188095d8218603102cb8576086180c476086180c4382e815821860311d8210603102cb8576084180c476084180c4382e815821060311d96018809422bb0430c0620457
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 2739 1564 0 0x314702600c0580301680c0180580180b2878cbe27e80c0980b00602c0180b00656f18703601600601600606c0180518001ac01805806c00c0a301600602c0362560cc318f0c31960881c059e31e01b0130360599f674098631e08186032c30c658059a76dc098b387fc06c06182cc000180b00602c001801600602c018021606b00601600c35801801b01600602c00301b00300360d60361ac000d018030d600c0146000606c00c21800c0d8616e00c000006c058000300d8006628e02c00f0c7c5ff1670360000c06c0580303600c06c058031bb000580301600606c6ec018618bb81b0f3006cdd80301600c00003600600d80b00301600d8dd80d8f303601787f8030000006c00c0d9bb00180b00602c01b189fb0bfc5bf15f006376002c00c05800606c000c0d80301606c0580d800c0d803016000601600d0180014600000000003580b003016376000d88b000000d86ec000c0000000001b4060000d8003580058000000036376000d88b000000d86ec002c0000000006ced8c45c06ced8000d8ed801b06b3b686b000d8ed806c76c06d3b6c43c0da3b61ac0d9db0cb000001b396001b1e600d9cb0006c72c000d8359cb435806c72c03639600036079806d1cb0d606ce580d86580000000d8003581b0006b0001b0006b0000001b00d600d800000d60000000000378a380301789ba03602c0180d80b00606d89fe23e9bb01600c06c0180b01b00602c000d88b00006c001ac002c0000000001b116000001b0dd800580000000001b41600c300181b06190581b00611606c01801b02682d0260000da0b00602f1171e600c0581b19606c0180b00601b00602d058618001b482c0981b4161960003600181b06181b416621e3cc35806c658030698358000606c00c0d90b0d600c01a6574e00301ac0030d600c1ac00c000d88b00000d8b580ae7c0d9f573afe1ac000000001b065801b116000c41c28c000000000000d6001802c783795cb8000c0580301600c02c0186b003003602c00c0580300b006002c602c00c0581b06b03600c1a60d6002c00c058000606c0180b03602c06c00606c0180b1897b117214f00625e006c7d1d0d601897820365ad0310f0369d6f0d6851c32c0002b067036ad5e1373e9e757c3580360d606c1ac0d81ac0d83cc06c02d606c43596b0d606c00000b180d88b0000c3580181b0030d6568e00300001ac018008586b01b00601600c0980d80300036001ac0006c09803001b0d606c000311600c006c01801b0063d60006000d80b000c06c000c00d843000060001b00602c000c0000d80308b02600c01b000606c0182181b00606c7980d833000001b01600602c01b00185180303600c0d8018a300860018187b8a300308600c021803036001800d80180d801806c00c48c00c00d80308b02600c06c0018000d802c00601b00606c006001b0160018036000c03661fe00c036000628c018006c000180d80303600c06c00180d8030360031e606c01e1fe06c00180d8030a30360080300d8018458018b30000180d8001800d80180d801806c00c48c00c00d80308b02600c06c001806c00c28c0181b00606c00c518086000c0c3bc51801843006004300300000d8001803602c001806c0181b000301600c00d802c0060006c05800600d8000630c01800d803000d800186b006003600300d800603630c0d803036000c06c0183581b0000180580180b0060006c000c01b01600c005800c06c05800c030c00180b00602c0180b00602c00180b00602c000311600c09803006c00603cc04018006180060360062ec01879801803600c79800311604c0191460000300b00602c00603600c02c0180b0000c02c0180b0062ec0187986995438030d30067ab8d30000c0da34c01b9de34c00606c28c00061a654fe0000642c698031a60030360d6) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := rdLv WT 10 34 0x6090ed40623b048008731082c304800873108dc3042250010e6243048226010e6243048014931184c3048a9e0311d82400c40e2416182400c40e246e182112801881c6182411301881c61963c480188ec1200624557609009ee623b2ca8900311d8201ab3124ec1004398927608066c6493b0402926249d8201881c64ec100c3c64cc100c41e3276080624b2660ab380c493b0403035905970aec100c0d64ec100c0d433c9d8200ff303593b0401fe6249d8201820c82cb8576080608327608060831d64ec100f89820c9d82018208356
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1601) (nx := stop_x_6) (rdH 157 8 11 1186 1587 0 0x181b02600c0d801e0ee0ec09181d800180ec0184300301b00607600c02c00c06c1d80300b00300b00340d80301b01689381d80301694301600c0d80301b01603b0060160000301b02600c0d807600181d8430030360ec0181b01600601607606c0580180581b01600683b00602d11f4ad81b01603600c1d80301606c0580d8000311600c0980181b00606c018034c018f58002c00c058430030360003016000181b00602c0d80b01b00181b00602c00006001b01600180036000308b006003600c00d8031eb0003001b01600000c058000317600604c358030f3006003cc01600c6180000c0580301600c80c001600ce1f00b00301600cc51c0580180bc77f1b71460062030000605180030d6001801600c030c35a031e601600300b01b0031160063cd01800c058030161761ac0986b01b001e6003203000602ce17000630c001600c0580300580301600d89f80b63af8d780300b000300b00628c00f0cf986203000180b00602c0180586180181461ac0580180b00601600c0d640c28c6180b003634e1ac61e39e81ac018058030d600630c0a301600602c018058030260061460361ac0580180b00303600618132030618030022c61880c000c0008b00600d81301600602c0180580d8000458099018003600c001b40600c0580318d3803622c001b003006c0580180b00d86580c34461e618688c030c01b0c322300f302688d02600c322318603644601e6911813186511800618006c0c308b5a6efc3bbee30c0dbe116637e0c303601167dfd02622c6df01b038384580d81867dfc19f81311603604cb4bc61809bbde22c20026006c00130000604c018132d17000604c0018116002600c0018684c3cc30d0980618cb0f306190980798134268130061909830c84c03cd21302630ca13018604c032c3cc06184580d601b06b0458358186222c35845823001ac0d822c03638386b0c30261ac0986b0261ac0986b02302659de30c0988b01ac09801ac22c1b781300c303600458b35c619f6f3bae04c4580d81306180d800001c1c000045813) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1 ++ stop_d_7_2 ++ stop_d_7_3 ++ stop_d_7_4 ++ stop_d_7_5 ++ stop_d_7_6 ++ stop_d_7_7 ++ stop_d_7_8 ++ stop_d_7_9 ++ stop_d_7_10 ++ stop_d_7_11 ++ stop_d_7_12 ++ stop_d_7_13 ++ stop_d_7_14 ++ stop_d_7_15 ++ stop_d_7_16 ++ stop_d_7_17 ++ stop_d_7_18 ++ stop_d_7_19)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1250 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := rdLv WT 10 64 0x182400c40ceec37a2400c47609002f2623b048018817c2cc057609003102fc30403102fc9d82b00c40bee2400c40be175d42400c40beea609003102fc3048018817c10c31c2400c40bf0c1200605e17dd82400c0f42fbb048018f591d82400c4316ec59a2400c4760900310b8bb04030792330403079205f76083d80c466083d80c40beec1201404c4760806206993b05601881a5d42400c40d2ec1200620690430c7090031034c30480183482f7609003119ebb1f38900311d82400f7988ec100c425f2760ac031097bb04801884bc12c3048060c425f0c1200605e4bdd82400c13497bb0480393311d8f8c480188ec1200e34c47609000526205980aec12000a4c4860800a4c493b048002931250c15e2400149890c15800a4c476090005262025860900c029312182400c4396ec12006207576090005262075860cd1200623b048017b311d824001497b312182400c42aeec1200394c47509000524653048002923b04800292023760900052605eec12000a4c0f5d82400149826bb0480029306f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 6562 0 0 0x25606c05770000016301b092b294034c06c358002ab804ac2c60000380256001b2d6400058c147d506b0080004ac01806c00c02c0196b153c004000000b180364ac44018430a2e00c219100180b00602c0180b00602c0180580306b03600c2180301b0d606c00c0006c0580180b000c10001a6006c1ac01923084000d300601b06b026092b01001a60001ac00c009804302606c0184300606c04c0d801803694c277803694c166003625603624600d8018b30f3c070e006c0580180b01b2530001b08694d08600d84303600c00d80308606c05a5300d92980d88b4a6009ce006d25308606d29859801b0b30001b08600c06c0182cc006c00c59878e037f003602c00c05850360045899e06c257890e11fc23786b0010fc00004581b40611606c6180ffc07ae0033e11606c858022c06c00002d610116000d88b00006c0000000358000000006c1ac06c1ac0d963020036001ac100360000010c000000360860360860efc01b781b00004300006c02180000da4a6a0406b0360021801b008ce0043002010dc01ac000408648c083e03ef01db803670d600039c0430369ac02181b125340d92981b11694c0040000d8045f010c00d802180006c10c0180d80302181b25600c10c06c9180b04300d8018430ebc06be006c058b300606c018b30435808ae086085e0d602180300b082e0060e9c06ae1ac0010c0d92981b04303611606c022b802180b01b00603602c10c0181b25303608622d010d60284572002181b4109c1ac04300601600c0da02181b006021881e0060e7c069e1ac0010c16606c101ac0d80021800006b03600b300360000166000f7c0000010cb1808600d808b0000040d9210c0001b0860000000fdc000017c00036022c0000040d9210c00001b08600d96b003658c0003610c20000000006c0030406b0360021800000008035801b01600602c9581b0218033462cc21803006c019630360430065ac358000021800036086006cb58006cb18116000000022006c21800300006cb18008000001b05981b0406b0360021800006b0360000000166006cb181b010cb586b0000043281b0058d036524218020b18036035801b08606c2181b00218001b000004300400d800043000000000d82180d8000430365ac0281b00400b58206ca483580d8043006c2181b08606cb580d8b181b00218000d80d606c00000000086000000001b04301b04303658c0d800086000d808b00000001b04301b043001b000000000021800000001b06181b0022c064e30c18b82f70260016b8004580030c059e02c7011606c8580afc006180d80000022c000d88b00000063e06c18782ef0d600028c00000000d85180d8518001b006b01b0a3001b40cd40981b02681b40981b02681b0010c00d802e700008609582182560860131a600002192304312b04312b04312b04302642c10c0986b02181b4d600a9c01402df010cad869808600c02c018430032b610c858430d6002181b03303602606c04c0d802df021806c05804301603600c0d81981b01311681303604c81b5010c4a182df2002181b28608650c34c04300601600c08606c01808606ca182180194308642c2186b0010c16606c1028c0d800000000860095800010c0166006c000005981b040a303600000004303600000000598006c11600000010c03600cd18b308609581b086001806c00c02c0196b08622c04300658c205181b0000000000000086012b010c0958028c00d80b0030160018205181b0000598218030361043200c0d80311608600c0d800116600000010c12b00a30004300606c04c0d80181b026001801161b1800180053e045803604c8580030c052e028f0008b006d8c08b02600c0ac06c000001160006c4580003600000001ac01b0001ac0000d83580d835800000d835801b006003600606c043006006c0181b000308600308600c000d80180006c01845813006036000c06c0182181b0060360060218018116006c0180003600600086006c0218006c10c06c10c006c010c03604300d821806c0030406b036000000002180302b0036000043004ac0000043006c045801b000000218130001160036004300003608600d80010c00d8006080d606c0010c00d82180324600c036006b000000000000000004300301b00668c9184304ac0d843000c03600601600cb5835808600cb18406b03600000000000000430095808604ac00d6006c05801801b01160000000360860360860036000000000043000000000d800ac018918018958000c618030360598031f30030b3015800c32c02c00606c00181300606c0181b0060ad00308600610c018918000c15803026008030260061ac0181b00302cc2180192300308620000318600c0d8166000c7cc00c2cc00c2180304ac018130030cb00b00181b000605600c45801845e30c01a0300680c018c3041e081c0e381bf033e00c11600c18702600a3818e000b70d8c09845801815803027c35801810e04c358130d604c10b02622c0190b11604c01815803035822c81311640188b02202600c1581300302600c06b0130d606c0986b0261ac0986b02658c09803022c098032c606b01b026027e30c00988b01ac01f8003e000980302b01b022c06c80984301308600c22c004c95809821804c000db1809800c045800610c00c4580184310006004c0181300604c04dc000604c00c2180980192b0130060004c00600d8036c600051800cb06b00606c03fe01b7000028c00978cb0d6000600a3000001fc00000d603600c28c0181b00606c00c518430000622c0181b010c047c018008600614601600303600061ac0d803204c00c219003010c05fc000c958130060414603600606c01815803602606c00c2cc2181b03ee10c1af03622c2181b00a00bba011716602bc04300604c0181301b001dc28c002181b000c100d600000008600000000b300606c01b2300358000043000601600d02600686b00601600c21803210c04c358020e05f80e2c00602c0180b00602c0180b00601600c09704300610c0180de00dc002e04c08604c0580180b03600c9180324600c0d80304300658c0da04c458032d622d02606c01a80860bf80308600c0d80325600c2180303603781308600d3584371604c0d8000c043006002600c0980302601fe00c004300600013000c0d6102600610c06c01b23000325604c0182181300603600cd18b302180325606c218003086e2c00c02c0196b06b010c019630806b00000003dc5980000000067006b008602c00c05800305604c01a04c00d0d600c0ac0184300642180986b03600c9180324600c0d80304300606c0188b02622c0181b02680303604c0d80305dc098000014e19181303600c2180325600c2180181580304300610c018013008604c0d80308600c0d8013000308600308600c00980302600c098003002600c09803026e2c00ef00600021803002604301300325600260018203581b0000039c59800000017c01ac0002cc2104300658c0d810c0196b0d60043036005981b040a30360000b302181b0810d02606c0988b04302606c000df1660000002180005700a300010c0981b00268a8f9a5286b0867cc9215610c3584ac21c034a901ad090864ac21a4ac08f0864ac21809e4ac02f000786b010c9ac086000c5983e61663e600040cb036000016600d80095800400016604ac00166095806580166001820004146016600800000011c028c002cc0000864ac00010c0d800304035800001000004598000010c00c0ac4ac0d60010d35800008600300d8130068130034006c01900360030362401801340181300681304958004323026003600c06b00986b006c09b8b25604c2181300308604c16606c101ac0d800002181b1006b0000459800086000803584300365ac00218006581b040005184303604c21803581b10000518119600d604c05180020000d604c21804c21813) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := rdLv WT 10 64 0x6049100c493b024890031250c15e1244801890c0922b00c476090046a623b024a006202576049120062025860494030623b0248900c1890124480188175d4124480188ea6049120062430480188745d812448018808618e0922400c4860491200605eec100c407b2760ac03101ebb04801880f412c3048060c407b0a12006203d7609003101e82186384801880f6182400c407a08e18124480181ebb04801880bdd82400c423aec12003ccc47609003102685980aec12006204d860806204d9389003102685d75090031026ba982400c409b0c12006204d0430c7090031026c30480182687d760491200609aec120062c24763e51200623b0480503311d82b00c41baea1200620dd760900310108dd863848018837618279e80188ec5922400c476090070e623b04285003102cc05760850a0062430480188b95d823fa80188ec10a1b00c4710a1400c40baea10a1400c475304285003121821428018808618e10a1400c486090031227bb04031037c9d42400c40deec12006206f0430c7090031037c30248900306f7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 6539 180 0 0x61803501a00d0180396630d1200611600601600c22c3ff00622c5638a3116553854394fe52f851384fb803216071c0190b13ae135e00301600c0580300b0064cb906e265c35843b804580b00301600c02c01aa81ac08b01600644230c35806180980300b00622c358132c600c22c018132c61ac0d80303600c1ac0022c00006b08b0e2e02d383580300b0036008b01600602c9584580d606c0801861801803600610c00c9580018567822c018130032c600c0d800c001160000184300610c00c95803035800c08cb0358038a606c35800601b0210000028c000000000010de006b003602c00c0582cc0d8205181b0153e000b3021801b02196308603622c08606c000000008600219c0000000005181b0032c6000028c004300300000028c00d80b00301600192b08658c014606c88b00629dc0404303620038e6000196b00622c00cb1803036803028c0181b2c6082180303629dc0185180000860060a3001895801843003006c0030d606c01911600610c00192b03600c0010c00d80432c610c0d8000059801b08b03629dc0000002180014600008b304383602cc0365ac2188b0432c6280a303602181b40184300606c018058006c22c0d80180021800c05803016010be0a3021806c804203581b000000000004304ac00d600421804ac2181b000b00602c018043166008600cd192305086000c4ac810084035800002180d62cc08600d35803dc009a7002180100215c00d600008600648c01821880304300324600c10c00c95800200c0041ac40181b00300001660006059800302180304ac018010c00606b016000c100d600000267c0086000213c01ac002180301606c019a32460430064ac0d810c0181b0430069ac06b04301606c00002180b0362003936001a0835a00c3580180218000300860030358006e2c00580301600c0580301600c01600c0580800e2d80304300303600c10c00c958080301041ad0061ac00c0010c41000d35800c010c00c95803021800c0d60430039962cc21800612b000806b0000000043000180b00602c0180b00602c01805809581ac002180b0030160c303600458251c61890f11be04c4580d8131860021dc116000438030c106e0022c0990b0407800c301b000000458001b1160000024fc0d890711ae1ac000021bc000003f8000d86b000001b0d608070036116009870497806c00c03600300b0060860006c0580180003604580d930e227d0260fdc0d80300d80302188b0130e0004493916e06c897204c085f00a0077006c10c041780d8b1806c10c01b163006c2187ff00da066a04c0d81340da04c0d813406c1992400d808c7008af0c8c09a00215c010dc12b0260027b2325604c83324604c9189581301ac0990b02642c0986b104e06c08625604d3584301f9d9180958135022fc453b2300308600610bcad800c02c0181ac42c35903e08656d3580b2b61f7c0195b01600606c0cc0d80981b013203644b94322fc06c05908602c0d80430069acad80b01b00606c0cc0d80988b40981b0264a227c0da250c45f932302600610c0d80303603380308606c21801842728600300b00600d62161ac81704328602c00c0580188b1040d9086006c09806c00c01b008e00c01b00610c00d804304606c3eb8030006c843401b013002f81b006007f703608606c1180d80310256001806c00c02c86b00340da22c00d03600c02c0183f7108606c019006c958880338000c0580301600c058030160a256035806c35801b01600602c16606c101ac0d80000000086012b0000043000b300d801ac0000010c01b011600040040d9210c000000000006cb181b02181b2c6006cb58003fb806c218001b001806c09803409801a003600c801b00648c0192300606c01810c01a6b32300606c01822c0181b02680300d803409824ac2191801822c4323026003600c218018013008604c0d80308600c0d80981b003006d2d861800da5b01b9a601b166001b1664ac06c48c0c3003000d80b00300d92d8000d8134b681300d816601b00622c0980b11604c0180d80b4b601b25b030c00d8618006d25b02606d2d8598001b166001b16618600d88b00601b00c3003000d80b003016030c0d8011607a71861dfc3b381311603604c61800e2e08b0000fc00618458b18458b1800458b184581321600c301b0045801325600061801b00008604c0006c10c036000021830c06c30c01b00002180000d8043000006d25b50203581b00008603601d7c00860041cdc0358000005e082181b246070f037380d60000021813125b40d92d830c00d8061800006c03ab8086006c10c01b9a601b086000d8b30860c3006c45803006c9580304301b24602c10c1860060036010d600e9e0434ab1cbc1ac008600c02c38380183580010c0d92d81b01303602606c0218e9e06c808601b01622c0980311604c0580d8030364b606c04c45a021ac0143a790430269c610c0da01c9c1ac008600c02c0188b40981b00606c4580302181b1bfc00c1ac0008600d808b00000103648130001160000003610c006cb580010036010e698059806c00080d606c0000000000010c01b2d600377800d60010c0d830c0d808b01630000458230c9004c10c06c098061800d8132d600008b02610c206180100000027011606c0996b0030c22c0181b000c03600601600cb580458032560458163000008b01862006811600c21800180b00602c0180b00602c0180580308604c0d80308600c0d81304300610c018003604c0580180b000c04580d606c0043003608611600c0d845821845800d600004300030360000000000218030003622c0000362d60360003580000000001b06b01b06b00003600d60036819a42c06b10b01ac00b984303604c21806c036386b02605cc01ac12b00000035885835885835885835885806b03604310b0269ac035b8035842c3582181ac35f81333601ac0d81981b01303602633603666c35f81ac0d80300b0061ac00c8581ac10c858006b03602c06b03600c06c0cc0d821601ac42c3581b31606cc582189430d7e4000d600c02c0181ac0d80306b00610b06b00321606b04321600d600196036005ac0001acb18000000a300000001ac000000001960d600c0d8003005ac0d606c0184300658c3585ac00000051800000000000006b003602c00c058006042c000518032c1ac0181b06b10b06b10b000028c08cb0d6000600a3000000d604c02181303600c2180303602606c00c01b3f606c0192301b12b05980181b1860000d9fb00602c018001b1fb006c0184302602c218130060001b0267ed02601b1fb00d8fd816600d84300601b00b3003036186006c30c0000da3f604c0d9fb00602c0180b0b3000006c0b58000000d83378001800000000003610c0d8032c6006c9580001b08610000000d8016b00001b2c600000000cce06c323863708603610c800000000000000d83580d8358006c458000002036000003580000000003610c06c10c06c30c003600000002180000000000001b008600368fda10c099230842216035885801ac0000010c06c0317800010c0080006b0004301311fb40d8fd81b04301b00608600c03608600c0992301608602c0992b00608600606c30c00d80618000001b00c4e0021800000d80300b00610c01921606b00061f0043006b08606c7ec0d80980d80b010c0980b01b00606c04c0d8061f02180d8fd81b01300601600c10c0981b00608600c0981b410c01910b00d621606b000861430f900001ac218036042c00d80000860006000000000001b04301b0430001b000430006c06181b0022c0bee30c2f385cf02622c06c098c300169c1160000f8030c0aee054f0008b02642c0a4e0030c06c0001008b026819a810001a610c0d81308601b00b8e00d3006b00958006b08601a60003c106b02648c0b3e0547006981b0218358134d60143c01ac400b7e1a61ac2b60358430d306b006016165c58f0d614dc0180d3043003581b033036001a61ac5bf01b2b60028f86b00686b01603600c0d81981b0131168080d3043128616fc8358131430d606ca180d606ca180d610c34c1ac01805943581b00606c51700602c38afe1ac29780301a60861ad358141c006b0958065800365ac010000014610c06c2180000000055701ac0d8430012b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := rdLv WT 10 64 0x182401c4988ec12006204576090031011845861171200623b04801882f5d82400c40462f6182400c3b48ec100c49119760ac03108cbb04801880948cc3048060c42330c1200620212330c709003108cc3048018808c8cc304f6d00311d8f74480188ec1200aecc476090070662396760806249cb3b0560188e59d82400c404b059d8240306241676090031010c1676384801890c12006202f0b3015d82400c405f0c100c405f276090031017ca182bc4801880be182b00c405eec400c405e095d82400c405e096188060c405eec1201831017c09003101785d75090031017ba982400c405f0c12006202f0430c7090031017c3048018878dd824009d988ec100c4907d760ac03103ebb04801880943ec3048060c40fb0a12006207d7609003101087d86384801881f6182400c40461f6182400c0bc3ebb0248900311d823f2031198236203119824009e988ec1200304c471200620b160922400c4162e1252a8900311d812448018816602bb024890031218201883ad981244031075bb043bc06233024887780c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 6101 361 0 0x182034c0010c02303608600c9180303600d4584300606c10c1188b00000000000000010c0181b023003046000c02c01a62c00d1a60089e1869828432b00301600c0580301600c0580300b00610c01889f08662c218d3010c0580180b03600c9180324600c0d80304300658c8d311600cb588b4c581b0065e1b2b40181b4043036000c69843100060086000c04300184300610c018010c001834c0d80316b046006a2c218037d6006043006a2c00c0d80334648c08600c9581b086000c21b2b00300b0065ac2188b010c01963080d30010c0181b0069ac01034c0142180196300100000802180325600004301600602c0018158034cd801a34c01815803086006a2c0d30a2c000610c01804300605600c21803112e10ccd8431a6002181b00648c0192300606c0180d311600c4599b03600cbeb516803036808606c0018d30862000c010c001843001808600c2180300218000c0d81180365610c01bc30030218036560060b3036080d606c0001166008601181b00598218230361080d608608c0d80008608c036016600000021901830c058011630c406002b01b01630c011601600d8026036016036000030c3adc1d4e0011602c8583a1c0004580b1bb0006c458000006c3760016001b0160000000cb01b0cb000000d86b01b0cb001b005800d80580d8058006c02c48c02c00d80b08b02602c06c005802cc02c018b30060006c00582cc0180d80b0b301600d9ab03622c00d80b00006c02c0d9ab01580b05602c0002cc06c2cc006c02cc0360b3006c2181b16601b0001580b00610c12300581b002c0d81301606c0580d82b00b0360ac0581b000b0d621602ce9704300160062cc02c0d80b0362cc058091802c0d800588b01604c02c0d80b03601606c4058f58001600c2180b0062cc02c0d8058b300b03600c0d8b300b03600161ac42c059d1e086002c01800ac036476015801b016006c00158036016006c02b0030036010c1181b0062cc0180d82cc0181b010c1180d8030002cc05806c040cb03616606c0588b0000000b30d180058b301610c80b08602c0d80b05602c00002cc0d80b08602c0006c0581580b0d1802cc1a302cc03600601600cb5832c0d80311600cb1840cb036000000b30d18816600c21800180b00602c00005981b0030001b01600602c68c01b011600000000d85980d85980001b0d181b2421803602cc00d8430000000006c24600819606c00b3006c958002cc48c2cc48c0181b00608b00606c002cc1a3123000180b00602c05980b01b002cc00c009804301606c0184300606c02c0d80180618406186002c4590180b11618620306180d8059cfe30c203030c406002b01b0160000000c301622c06c02c06c000186006c06b0000006c30c0000006c00001ac002c000000000d800b006006c0580003601603600160006c02c04300b0000d80b0c303602c06c0058006c10c080006c05801b0043000036016008602b0160ac05800036001603580580218000ac0580180580308606c02c04300b036000581b05602c0d80b01b05601606c1580b03601603600c04301600c0d8000580358c301630c02c0d80b03601600086002c7ac000b00300b00608601606c2cd158e5f395c19602cd15859ccb0b300602cc00c95859891859803618602cc0580180b00322b00d84581b02cc21a2b42192b03600c08600c012b16600c10c05a2b166036456166a2b00e4f391c19601669158431668ac2cc09581b00180b300300d80300b006c30c05980b0030160065505d88b186383ce071166f39bbe6df8c31b3e6b78d5f355c69f9a6e0b61161ae6186b1161ae618c7f08b265c35821f80b5c45829f013e1ac18680c35a0319630c35822cd1714604587ae1ac85820f1a0e1ac858acf265c35830c4581ac08b0d6488459630d60aee818622c3588b06b08b06b008b0006b08b06b0045835830c0d80996306b022c1acb183588b01b0035830c06c011606b0864ac22c06b001b0264ac358006180d906e08b06b0045800d600610c0d84303600c09803045800c02c01b004580d86b016006019606c083700028c0000006b019631dc00005181ac0032c03600051806c006b000028c0002181b0016600010c0166036000002cc0d8a303644581b1bae00086403605981b5001bae6e78518010c31bc018010c00601600d8458043016006016606c051911681b1b9e0010c9581b00601b00005980d84581b1bae0000010c05980020021802cc06c0002180362c60002cc0da80a30364dcf00b3006c22c0d900010c2ccc67317c00432568021816600d8458d0f043163021800d8b180021a03581b000000432560000010c06c00d6000021800b30036010c0002cc06d22b50201ac0010c06b166034bc000118ae0000004782043246043256006b00021a6b019fe00218915a2cc8ac59a8ac004358000b30360349c0430256008732c01843006016600c166a2b010c91803010c95803010c9180b010c0d80d6010c91833dc0a06b00d1f021800c021800c02c56c06b00869ac19de08602c00c0d91581b00d606c0219a3e4ac0d80b002180b01b0064ac2180b04300606c8ac0d8a0281ac01468f902180184325600c04303600c021800c02c01991843286035804301600602c00c16606c100020a3000008606c000000059810c0d810cb1843001b11604303600000860360018201ac004301ac0d82180324600c0d80303608600d35800d6000142000000000000860018011630c333c000c00c7f011600d81301600602c0180580d800000c305678008b00642c17ce015ae11604c001b116000001b0cc7000300031dc00000001b0d6163e0001b0d60bdf001b006003600603618de00c0000d80308b02600c06c0018206c000c2180196303600c5ac182e06c018b181b000603600c21803006cb18030116006c0180003600606ccb700180b00602cc67317c0000d82181b2c60362d6001b010c5eb806c003409801a06d02600680d803206c01900360325c0321c38b01680c570073700025600c05a00c9180324625600c188e1ac9581321600cc2f2164ac0986b181e06c08625600d3584302efdc580958130000602c0181cbcad800181b00602c0d80b01b00181b00602c001861f86b006309c85801980e0860018ad803086000188b00604c00c0d80303600606c440100610c00c0d80303600c0e4e50c0034d600606c0181b0030dc35803183e42c00cbff0430069ac176e00c286000c04c400300d800600360000c01b01600c00d8000c6981b0062d60bf703600c010c175e00c0362f3c00c043006036000300b00688b0034006d0065006c9588000c0580301600c0580301600c02c00d81ac0d804301600616600316600c218017de005d38423a25606c019a316610c12b03610c00300d8018058032d60d60218032c60acf01ac0d80000000000000086095810c00012b00365ac000b1803612564806980d86b0000009581b02d622c0d88b2c6005ac01b092b2485816b01b216012b0365ac0012b0036022c001000006c08601b2c6000103648430405e7801b086040000000036000c02c01a04c00d001b006400d80324600c9180303600d359c580302180303600c11600c0d80b401806c01a02c125602021c580b008071f04ac09804301606c0184300606c02c0d80181b0165a395de2b9cadf0aaf151e14610c4f789cf01ac010c958432560358008600034648d16610c5982184ac5bb802d5c167e01ac00010c0000000111e006b008602c00c4ac2cc000c058030160021800c0580301668c2cc0180d80032dbc0169e00b3701ac0d8000000043022cc218000c0580301600c0580301732c004304ac00d6006c0580180b00648c00c4ac00b8700630c2d9c0181b2cbc018c3003002cc000c0b3001832c00c0d800301600c0580301600c05800301600c0580300095800c918018958008031160061ac0181b2dfc018c30b5f00606cb2700630c00c002cc0000c2180304ac0182cc0060cb28b3005aca6f16628dca0713ce26fc010c4584311610c45843116021806b1161ac4596300002d60d62045984300061160000000000000443802180b00301600c02c019630056780001aca006cb5800058c0a6703628bc9ff13be26dc06b008600d84303610c00d8010c0d88b302180340d843000c03600601600cb582b3c06b0360000086000000000021fc00d6006c0580180b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := rdLv WT 10 64 0x304801880845ec3048018877c10c30480188084e5c3048018d391d82400c69c8086182400c40429de18e1200620c58136c7090031218e12006205980aec7090031218e12006220984b6c70900312182018809d98e100c404eec7090031013c31c2400c44c30c5aae12006243040ec062331c20760311d8e1201d80c48638403124ec7090031250c7090031053c3057b84801890c70ac0311d8e122c031218e12006218986384801881161824034623b1c2403462431c2400c404b0c70900c1890c709003101fc31c24004c9890a7090023298e1200476384801010bb048018818dd8e12006206386384801885a618335c2400c486384801882a6182400c439e16602bb048018873e182018873e4ec12013e4c47658b1200623b04801a6f91d8236e8018816602bb046dd00312182400c4806ec1571400c47608dbd80623b048018920dd82400c404616602bb048018808e182018808e4ec15806202376091831011bb0483101183f750900202365304801011bb0480101082376090031011adb8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 5633 502 0 0x3516001834c66c019dfefac019f5843001adee086000c2180186b10b00602c80195b04300606c00c00fbf002c3bb95b000580303588580b410c005803000581b02602c0d80b036402d6ef08601603600c218058000c086001806b006043001a10c018218001b23006035808633bc00c058030360060058201ac000000008602c0d80b3462cc08602c9581b02180b03608602d3580d608602c0d80002180b0360166023dc01ac00010c0016086200b93600160358086000583580060058035808601606c02c16cf08600006c8c000c0d809901b00180d803210c00180d621600d0430fbe00602c018430038b600648c02c8e585c577cadf802c0183b14670063d60002c8e3801833003036000301600c0580301600c058033d60034d600301600c0580181b0031230038b6006ccc040190b10061ad63f2c1e2bae56dc00c21801a0ec517d67f0018f580200c2188032868df80183325600624600595c018c315ef00606c01600c0d8a678031eb0001600c5980181b003566000c0580301600c0580301600cf5800d35800c0580301600606c00c12300325600624600325600200c8588030d6b278031862bce00c0d80184300340d8a63a001a6b0018f580200c2188032862cc00c0d80058030d602c018c301630c02c0d80b03602c01a602c7ac00580d601606c02c6180581b00606c6180581b00580181a608600d608600b01b00622c02c4580b00606c0000b00300b0061ac4580b02601606c0581b00b062c0d80b03662c0058f580202c21880b28632c02c518600b5803632165ac22c85830c6a789c70116363030c4596300002d60c324018c3000621600601600c4598b53dc0188b289ea2398b0034fdc13774a9c247e247e1b190b00301600c0580300b0068dba35e22c89f8031168979a8e00647788ee31618380b00301600c02c018ad7ab4ec4d5171b1831605290b28c301300601657dc0182b5ead3885801aa2e08cc5823031626de94f9237246e21604c0180b00602c358130d604c76f10b175c0180580301ac00c18b04321602c00c05a50c8590862160200c3580303600c0d80301a626ce000c06b0030360018216006c4c1a6086551c0d60860000c06b000db188588b00604cacf8030d60060c582300331626be2a7e00018430032861ac00c099400d96b00002c603600c4c034c06c3580361ac0d86b0003606b01b240181b00060d600601600c56bd5a76c6aaf8c4c3580300b0061a6a77803143f50dc6980327de48d30d609aba52e122f122f0c4c3580180b00602c0180b00602c0180580306b03600c3580303689386b006239c0358d30d617f80b00301650360d600c02ca1ac0d8030368030d6aaf80186b00601600c10b003000434de186b086134f4a3c9139227000000358c300680c01a0300630c00188580180580311662cfa700622ca5ba85e62c00d3e704d1d287090f890f86c642c00c0580301600c02c01a3ae8d388b038e00c45a23e69f9a6e26bc0191be2378c585ee02c00c0580300b0062b13543d5070c5814a42c0d90181b01300601600c42c0996300606c4580302658d03600c35803543d5070d606cc581b0316267e93f9217242e21604c0180b00602c358130d604c1ac76710b173c0180580301ac18b04321602c00c05a50c85908621600065ac0186b00303600c0d803001a6266e000c06b00303600196b00303600c0d88b003036001b130698218034d6101ac10c000301b00308600622c00cb18001b6310b11600c0980196300606c006062c0d80198b132f1000d358000610c00ca186b0030261ac0181b0066ec019bb00606c00183580180580315b1aa1ea8380300b0061a67cf80314af509c69a83e00c9efa7ae48d30d60993a4ee120f120f0c4c3580180b00602c0180b00602c0180580306b03600c3580303688b86b006235c0358d30d617780b00301606c6ec0d83580300b0065ad0d606c0181b2d600c143580186b00601600c10b00010d37861ac2184c7d26f240e481c000000d624600b03600581a63cc058f300b03602c0d80580308602c0181b01606de180b1eb000582180b16601606c02c0d80b12300b03600c48c002c3588580b006002ca182180b0100662c4018d300378600c218f5f006f0c00d3cf786261e1eee000c10c443c003010c00d0d600c90b0035164ffc00ca18218035531634cc58d34c58d33168d30282e78610d4581a606d248d03680869ac5161a622cc588b3161a63d7de18260e933847fc00014581b14583afc8c9f119e10cc58431a6008606d04303682a821a98b1a662d469a8433d7c019e180308600300b006021801a8b0d62161ac00c4bfd25f23fe8fb91f728b08600301600c461c88384328610ca1800196b00622c00cb1803036200c6996300606c401bc300610c00d3c778625ee000304300303610c001963006656006021800686b006485801a8b0069ac200328608600c0d8d581b0432d688b03622cb1a4a34c0d9f2e00de196300606d4584300308600c02c0180430d62161ac00c4bbd25723de47bca2c21800c0580304303610c0d810ca184328606c90c0d8216034c42c3e3d02012e7493c8f391e701a628c0d8a303608600c02c0186981b11600c0981b00610b0d30032160034c10c8581b1e303604622cc5806b18b01a606b08600c02c0188b31608c0d80303622c0181ac62c00c0d3096fa48e477c8ef800006b25716c7ae01aa3d6a26b51eb55555557963d68f875d9a925e5aa3d6a8e7a33e8bf81ee89ba1fe697992e4d3918e3af8d8e3178b8e2339e585ce03d600625716c0192b03716c1eb00606e2d809eb401c5b07ad16c0189180301eb8b60f5a2d9455003507ae2d83d68b600dd99efe006af2c0192f2d03d650e2d83d68b600c59a32e00c5980328669380187570c4e50c45f3cb2860001935801805945514018058037e67bb8032bf30064bf3401805918f10f7347c00c8bf1d3c6bf187c5bf115cfcc2df0067ac019eb003026b00b00602c0180b00602c0180b00602c0181660806b000045980010c005986478000086002cc08606c0869ac006b000010c028b314043580a463c810c45dc01804300604300180580303614300301ac02180b003016000188b00604c00c0d80303600606c440100610c0181b00606c0187472860018086b006485801a0862edc018a18800e2d800181b00671600620835a00c01ac00c00431099f0006002190ef00610c00c1ac0d81981b01311681303604c9481b44a190f7264604c00c2181b00606d00610c00c44f28600300b0060218019430d62161ad04328602c00c058000c06c00606c01801b0000c006c00c01b0018000d8006006c00c8580190b0030360000642c01800d8030036000606c0180361ac01800d90b00600d90b0060360000c006c00c01b000600b18216000658c10b02601b0061ac00c01b0130030c316310b00630c42c58c42c0058c0181162c621604c4580181580d8000021604c00302160000b1801b10b00648c01800d8032d6216016300601b0000216058c0042c0184300601b0061ac00c001b02610c0981b00610c0181b01300301b00648c42c0181b000c03600601600cb590b00b18216000001630000010b00180b00602c0180b00602c0180580308604c0d80308600c0d8130d6006000d813016006006c085801b0000008604c00000d82180d8218000d800021800000d8004300360000060079800181b02b0062cc00c0d80061ac00c4580188b0030d600302600c0d80303600c15800305600c098000622c00c3580188b0030d60000622c018130030d600c0d801800798000181b0061ac0186b00311600c098b3003036001816b00001a600000000003580b00301606c1ac0192300606c0188b0d600cb183582d600d303600c0d800006b036000c0d83580324600c0d803002d60001ac01963000034c0181b00000000000000000d600301b06b16b00606c5ac1ac5ac1ac01806c0188b00000d300606c000000000000003580181b05981b011603581b00000000218022c01ac00010c0980d821845813036116086116003580000043026002b001a10efec0191d800601b00ac018b3006246003256000606c30c0180b00601b0b3000304600c0d80303600c1580347600308600305600c0da00610c00c21803123000032d600c118018d300606c00c21803036200ded801a0fef6d000c21800c8ec00300d800c21803086200c0d8b300610c00c9180184310000303618600c0580300d85980030042dcb5820ae80783f9c36300622c8584580321608c018158030b6006022db1823016e00c118c300680c01a0300630c7d78fa71e7e3c3c01885823022c11833e00cedf04622c00c0ac018d30000002d608c45800600d8032d60010af429c00104f401c1fbe00001a601b0061ac00c0d8006980314600c06c019bb0d300606c1f3e0f0700034c00d86b06981b000302b00696b1a6006a1a600c0ac0181a60b58d3040fcfff07eb851600cb180a2c10d00608600c0ac0182180308b70865ac218d3210d516015e0860018431f2e00cf3708600610c018430060867cb8034d6a2c10c018b1808600ca06c0858010373fdc1f9e069813036013003604c2181308604c218098430518098a3007c78000001a6085813010c0d80981b02610c09800d84316308603604d23b52e634cb9a34d2e634cb9a34c10227361a68434765190e22bc2197308634c04380610d1d8432571ac7c39e8e7978ee7034c9ac039c76b821823b10071ac23b46b23b1e606c00cb1a3b01b2e600c6981b2e606c6991e600681b47606c11d8001139b01b51d843047606c2191d81b0868d600c218018001b12b086006006c2191d80308600c9581b8d61efe3c9c00c0d80308600c48c2181b059843000302b00699b00346980227d61a600c0ac01843006229c2199b08634c0430068ec01a3b00301a633606c01afac0d803036fac218034043000610c7bb8033c7c2180184300610c01935808600c0d8f7700658df584300560030230031a610c0191d8003000086000303600c2180300218000c6981b0062d608c00d39843006103600c08600c06c) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := rdLv WT 10 64 0x4801881741fb89001326205d7509003138ea14100311d4201880c5942400c4062ea104f0188ca1202780c4750806249942400c493a848018829dd42bc480188ea15806232848b00c4750900066623a8480188095d424030623a84801880fdd424004c988ea12006056ca12006202b750900351942400c4a3b0480189c760a080188ec100c4062cc104f0188ca60806249d4c1200624a14c1200620a7853057890031214c1580623a982458062430480033311d4c120062025853048060c485304801880fe14c1200264c4860900302b66090031015bb04801a8cc1200620210b3015d82400c40430c120062021413096d82400c40430c100c4043276090031010ca182400c404229e182bc480188086182b00c4042ec122c031010c30480188084c4c3048018808412c3048060c40430c12006202107f0c1200264c40430c12006202112b06fd82400c40430c120066fe40430c1200620215cf0c13c7400c40430c1200620216170c12006172476090030b920218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 6295 737 0 0x6180800001a600000001b001a6001b0c301b0c30006c30c03610c006c000f3006c0007980d8798006c00000d600000000000036035800d8206700d1bf5efaf801bdfef5f8346eede2f00676bdda73a3eeedd073460276e9d78041dc33301603466db80192ce3df8dae3438c1e2639dd868eccc05816f00602cd1c0ce00c48c01a1ad485803485a86b006a10c01843776ef380308600c4ae3d80380600d3584366600c95a10c01843495803819c0200346fd3beae006f7bbd6efc7a42d0d600c858037b7d0d683cee68dd5bc4e006ecfbb2e10dd5a00c219d574e8bbab73fcd1809d3a73eacc00c958034d6acc21803300c01843020de15980b0391e701cd19b5e0064af84349580308600c95a3db8d9e33f8c0e25f9d5867eacc05816700602c01a33c3e5cdd8f34604e5c419c34321603466d399be51f92ae25b8b9866e015f68642cfe39a352fc782e60490b003f8e68c1f270f5780002e608c618138f002162e6085813034604c358130d604c7af042c2ff83581181321602ae06b10805cc1184302610c010b02610c0992b02610c0984310b02607f1cd1a97b7c3583cde68cf0b9d8706986b34604e1c0417c2d30d60346335c4a7806b1a61ac32f5a6029e0d609a306b0918fa787c1c1ac0d90b10800000034c0d84306b01b026fe00000d300d6068c00000001ac0da406973406799cf0797375fe598134710570d8c85b9eee53901b90edff9b3e667944e4a3895e2e61938051db190b5203485b137a9de9f0b990b6c6229485a40690b02680c27c7c1ea77a7c0000b982318604cfc00858b9821673bc358130d6e3f8130d604c358131e9c10b0bee0d604604c027e221604c918858130d602e608c2181308621604d358110b02610c09a4ac8581308604d08610b026001a040000d3003604cdc01a60071dc000020d600c918358032161ac01b13034c0d84300610c00001ac0190b00648c42c800306b10b02600686b6c601e970000173008c618002164cbc00c0b98216739c35801b8de04c2188580308600c958130d600604c03581181321602c09b8030168a8dda1adb1bd4ef4f8d3376797cf03bbfe75ddd6f246986b8a604c9c088278626737c359bb38cedfb8cc7127e01ac6986b0c7d898097835a376a1ac376141106b03648c1ac0d90b00000021a606dcd86b0860d603604c7c000d606d3584034c00e2f800000003581b0404d1869a5cc6997346984307648c0efb873606982193bcea0edd5743583b1732160ec34c1a30262e9cc0d3086823b9b02730864ae0593984307700c1da6b4e6086e6b9a3086034632fc49b8432e610c69802192b07610c1d92b5398093821a1006973003469a5cc69801a8698203a8e3a1e7361a71cc32b25ee00301600c05b9b0cace67843006715dbef043006125e10cb98431a6021b2b016047c0180b40192300648c803091a624b986b006751dcd8431f0e4cac01a6b086cac0192b404325600d46ad52e634cb9a34d2e61a65cd434c0751ce6c034d4919ab2466ad406982e61a65cdc1b025dea2c0d308681fb9b005169ad4584329458e63843356713dbe70cb709270865cc218d3004325682192b545808b821a48690b034c42c0040d30d60430261ac06c09738081b8034ce5f84302610dc4702610c0984302610c04c218034c04c55834c42c34c42c34c42c34c42c0000d302604310b0268f1a5cc06b17301ac0000b983581b2460d62e60d62e600d30d603604b7c01a6000070fc00000006b0360068ca50d609a3248430d668c096b8081786a610cdef9a3480d6008724c6a610c0d18100d6000860358b30259e0002181bdf34606578247c006b00086d4c006b808625621001ac0008612b00869ac0860100aaa0d1925d1a4ac09638081385b648cdef9a34924ad3a325615b648c101a303681303604d0360d192006c095f8080f85b604d34610c19848c365c143e079f032f89584a70363a312b0260019eb6c958132460862112b0261ac0990b02642c0986b206c08625604d3584309581340325604c2181301a311ec00c02cd77b56e34fed2380300b2cef801b33eccbac9bac8f80199800c0580301600c0580301600c02c6c3801878f0cae125c95301600602c0dc7b01a300606c018918032c606d4458032d622d40d803503600c0dacdb80308600c0d80325600c2180303654c2180308681b0070cc0d180181b866034600c0d80312300300b35ced57801b4eed1f96b445a06c0188b00658d0368d190ccb3ae006cc7b30e06d40181b006cabab25eb22e00256e95781598430064ae1992b00610c080b856602c68c86635fc00c9984340d80308600c0d87870c9e123c93301600602c618918c3005ac01a190b2d611642c18635dc507808b1a188b0105ac08b042c04581b12303602000163006c016986b002c61ac01b0d606c358001b03581b08406401cb3080d2cc0188b0341e80cb990180b2e69661e6006cbf896630c004a1c403c363016c8798cf0316e80c30e59840696635bc00c61890e1e630db180b018e00c05a42030065ad01861cb3080c0590b0066eda3768bc1e630db180b200c88618901a30c80c18604cb180303622c018132c680c42c0181340602c42c0581396600c358031a3768bc00079830c0d810b49fc0180b00602c3cd907406000061a80c6188b00604c9180306181325600c42c0581324602c42c0181303607980d8c324602c61900630c0592b086181b000032d600c006c0180580180000360001835803001b00601600c05900600d92300600d92b0060d600648c0183580066ec00d800600d800c45801923003116200c42c00c9180310b0032560000188b00604c00cb180303600c02c01a030c30018000f306180000602d8ff0061ac00c4580302600c02c0184300303602c01841bb200e2983768a64837600cb19bb01b8a60dd80b0d600d01b46ed1781b0340e6ec698dd80b1a68a6036ce780332eecb79203622981b00127702200e18980b63dcdd86b0315e6ec06c358dd80b0d68a600c358018001b19602c018cb00602c46ed03637606cb59bb006cb5803006e2980d837602c1ac503600606d37600d92300600d92b0060d603648c0583580d8c30000101b736001b00d693780301600c0580324606c05a06c0180d81ac000001b1a320580d8d301b1a647981b1e681b08606c9180ce3873600d82180d183b0364cdba83b655d01b0f31160ec06c48c1d800013982180364ac1d810c06c2180d84303610c00d802180d8430760362cc2181b16610c0d88200065ac0188b0032c600c0d80300b080303658c0181b1006e6c0180580181b003649dcd91cc0003016c77803086314e00c0d80300b00610c02c80192300324620064ac00c91801923003256006206c0191860066ac3dfc00648c00c0d8218031226ad83635706cb59ab11606c4596335606cb98d32e634d280d9ab0360e6c0d80181b4d5a48c019ab24600c9ab49580383648c059ab24602cd592b00706c03618606c00c83606c145a4ae7ffb9b145803246a2c05a803016c739ab086313e6ac0d84335610e0d810c0d843036166248681b243061801b00c30020006c09279fee1a603628d21800001b11600c06c01830c34c0188580b0d301621601b00318600d80b00301600d88f1a06c78c1e6006c03cc0d800079803622c0180364ac0183580d9230160d60f30030003601ad247036006b000006c16624606594a1ac68c9262cc90a30861ac0003fbc35308724c3462cc901ac002181b033036080d606c0010c00003581b0016610c49316604312b04312b001ac00004301b0860d18b304200358000010c0d184ac00da22c0d88b40480360002db01b2460000012b036000b0000c02c0192b003123000b00602c0180b00602c01802c0180b000301600c0580301600c05a6b0bcb800602c0180b03600610c00c9580312300100642c40186b003086200003016803086200cadb3300312300192b001600c0580301600c058030058030160061ac0160d300158002c0d82b01606c0580d82b00b0360ac0581b00580181a608600d608602c6180581b01606c6180581b0002c00c02c0186b00b066c00056405843101656c0d80588b01600c4580581b0002c0d81301606c0580d82b00b0360ac0581b000601600ccd801afbe00487c1fce1b180b006016357cd5713ae00c90f11fc66c31701600602c6180340600d0180318600c42cba380b11600c4580b3c3c01b63487c0188b0161078035b9c0588b00300b006c4d80f601c33642db188a521658c018d8c0588b00300b003180f601c0cd842c90b81300602c0180b33642c1ac77f10b179c0d90181b0132c606c0588b02600c4581301658c0d80333603666c85a42e04c1ac0980300b0061ac19b0432169ac2eee21602d2b642c84310b03600c0d84301604cb180b21622c01813006034c000602c000c0d80301606c0580d800c0d80301600036260d3043006b04300642c00036c621600303360000301610c00cad86b00061ac00580301600c0580301600c01600c0580018058036c6c07b00e00c02c018d35fdc0197d75f3c91a61ac009078087ef862602c018058030d600c483806b1a61ac30f01600602c0d80337600cdd80303600c1ac0181b0165ac01b1301606c01ae7e02c0d80303602cf07006c4d20f00606c0581ac0581b00300b286b0030d600c02c0190b0010d37d61ac21812070d600c0580301600d358ba781a6001ac0d8dd81b06b01b0165ac358032d61ac0580d80301b01622c358032d61ac058034c90381ac0d805869805803086000ac05843091802c0d801606c1580b03602c06c1580581b05602c0d800586b10b01600c00595b04301606c0189180581b016246016200c69803086006bdfbeb000180b086000580301600c0580301600c01600c058000d0d600c90b0035161eee0034d600656c10c0184a34c2180184300601600c10c3588586b00314591ef0867ebbeb1458034d6a2c05ae0e803010cad8432b606c6ac0d82181b08b036b97beb0162c606c05a8b04301603600c58c0585168f781b04303642c8011e71f9e06982181b24303602e4e5c3c034d1e703614606c018058031a600642c006982190b03600c0d88b01604c0d80b03622c0181333603584300601600ccd8018011df0d30003581b1e3036001a603602c4582300622c1180b0477c0d606c0058000601693600648c002c0180b00602c0180b0067ac01600c05800d59801a1ac01921628033eb086200695b00642180181b0000180580060160000180b00601600c0d801891801c9b001600c0580301600c058033d600b00602c018000b034c002c00c0d30430035843002c0d8bbf86b006006980588b00b06b01606c0000642c00310d600c458130cd811800c0983580030d600c19b043200695b00642180181b00300002c066c0002c018cd80b08601656c002c0d802c45813006baf86b00b04602ccd802c3580b026000030d6003036021ac018d301b00181ac00190b00611a600cfac21881ac10c0188b003002ccd8058d34cd805a34c10227d61a6000065610c0581b01648c0592301606c05a6b01658c05806988b01622ccd81b0163bfdf581b0cac05810c05908602c47f84333610c698004301606d043036000b5f580059f8efac000b00306b10b01600c3ddc02c01a6b00595b086000599b01634c0eff7d600b03600b08602d6d7) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := rdLv WT 10 64 0x60924d80623b048b00c40b3015d82458062425b60ac0311d9601892660ac03124ec15e2b00c47609062037660881a00623b0492500311d8201892312ec158062189760abca00623b2c18900311d8240277988ec1200697e47609003101285980aec12006202586080624812bb2c031012b30560188095d82400c404a706102b04801880961821860311982186031012bb0420c062330420c062025760900310128458609001c6623b04800e331012c3048018857c12c30480188094c5c3048018a191d82400c50c8096182400c404a98e18240306205980aec12018312182060c493b2c0c188cc15818311d8240306220784aec12018312182460c404aec120183105ec30480a20311d824051060c4860900c1885c61824030620fd860904fc0623b04827e0c1890c120183109ac304801880fc2cc057609003101fc30483101f8257609001326205980aec1200264c48100c40bb2612006205d9389003102e8a7715e2400c40bae2b00c40bac245806205d712006205d04ae240306205d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 5868 1048 0 0xd83580d8358092fc00000101b0000000001ac0000000d9bb04a4f28f81b0030364ac06c48c06c30c0024df01b7f600d9bb00602c0180b00602c0180006c6ec01b0065ac0d80b2d606c01801b00622c0d80b25606c018006c359bb435806c6ec0363760365acdd80365ac01804a2f28781b00306181b00601618600049ae036f6c0368dd86b0366ec0180b00602c0180b0060cb000001b05ac00001b11600000001b05ac01b0dd8005802010000000d8002c6426e06cf53b46e01a60361ac0001b035818606cb180002d60aa0c316303680c00012679630b582c684bc0d9e9f68bcc07b00e2a1ea8383596303642d26386b2161a60361ac01b06b01b06b01b2c606c45a4bf03622c00d81ac06c5ac459bb18603601631161ac5ac90b06b40d96b03621acb586b00d8033762d600c0d800601b00300b00696b163116000000b180dc24e3d2e00682d600c35800180b00602c0180b00602c0180580306b03600c3580301b0d60060006c058018a06c1058d08f81b3d0ed0f97ff29fe035801b0d606c3581b2c60d1e01ac0d8002c606981b0d600d800c06c1ac0192300606c0188b00610c01a6b0080358058c00034c0181b000f3fb42e174f0000000000001ac0180003608603608601001b00b180d800000000000000860000000d90180001e6203000b01e620305d805801b01605602c0f3016036000007990187990180f32030f301642c0588b2030f303622c03cc0d88b0163760006c3cc0000006c37600160000000003637603637600006c6ec0361ac0000003648c01e60000000000d868c002c06c219000000000003658c00360d1801b12300365ac003658c0f3000000006c3462006c2180030000000006c05801848c001e6000001b2560001b12301b123000001b068c48c000c00d8048c0000000036003cc00d800000218000084001b000010c036010c0006c00430006c0921c0181b01600606c00e1af7f600b0062cc00c91800c95801922781b00690bc618019ab000606c2cc000c0580301600c05803016000c0580301b000032d600c4580196300606c91fc0181b2c600c0d92378037b600c0d801c34ef6c0401843100606c5980325600648c00c01b003256006246006244703600d2138c3003356000c0d85980030045ce5ae1171e0f000180b00602c018058e0f381c553803011602c00c0580300b0062c60000b58458c300680c01a0300630c01845ce5ac858fa747ee00c8580308b0ffc01c74f1cf88b0060000b1908781b3c0ece7800d3006c005181b14648ef22b81b16b22df2c6903e3e71a606c28c06c900606c00c02c0196b00116fc5ae02c60370838eff8bfb8031a6507c018d300301600c0580301600c0580300b00614606c018a30060003602c00c06c019bb0066ec0181b00602d645ae58c358f9f47de00c3580301b028c0d8100606c0181b003867ded8018b30071cc00c91801890fc0d803483e3cc00cd5800303616600303600658c0d80316b116006bdb000681b00642180301b00001805840181b00601600c0580181b003865dfd8000c02c0180b0062cc0181b0019230038e6006486e06c01a4171e60066ac00181b0b31400d96b00002c641fe06ceefb35e5fbca07806980d86b006c3581b0d60006c0d606c0018058032d600008b3c0b180dc1ee3bae000301600c0580301600c0580300b00614600c518030003602c00c06c900606c0180b591679630d6901d1ef8030d600c06c0a303600ca30c016b1630016b022e0ef186773d9a72fce501c85816b08b2160c31bfe2a5c45816b011642c11f88b000c02d600c2c60022c702d61170738ee38000c0580301600c0580301600c02c70f9bee2afc0188b02d6022c0580180b186480318600c058c8b1cb590b47fe8f5c0190b0061171df8038e5e38f116100634c01843003863de18edf800610c00188d30064c58019f2ef0c01b2b0f57003479e086000c2180196303600c5ac45801a82ef0c00606c10c0184300018058034cd801a34c022bf21873eb0d303600c9180324600c0d8034d600cb180302180303600c4580b11600c0d80b51600c0d80b0360032b27fe00301600c05beb01eaecac00c02c01843006263c2199b08634c02180b03600c2180303601600602c4018d300610c00e17f7d60000c0580301600c05803016000c0580184300b00301600188d30064cd801c57efac0184307ab801b2b0038f1c10c0188b0115b876dc0362adc01806c00601600c10c0d8b18030001b0160060000d811603715b9409c76e06c01806c01810c0185180303600c0d8018a300430030a300030d606c01911600610c001a06c01821801c73080180d80196303600c5ac45854f8010c0181b00605981b0406b0360021800006b03600b302181b02196308601b01ac08606c00004300b30ce7000010c02022af14604300601600c08600c00d88b08606c04301600602c00c21803008600c02cc0d80a3222d0368abc04300d810c01c70e06c00c006c00c06c385c0180001b00611604c0180d8003040d800308600658c0d80316b060b81b000c06c0184300341b3568d7d1a7c68e06cfec0d80181b25600e0d89180b35600d86181b0038366ac00602c0180b35706c16606c5981b1ab00d84581b8c5dfd803163036356006c058b18032466ac058433568430360861ab01b1ab41b2d66ac4581b11658cd5a357467f19b80d9ab036f6c0d801803600c02c01b0c30360068d58438366ac00602c0180b4d5843135606c16606c5981b28f3022e716b03cd197a038c1c3cc22e72d706f8f33afecbf97df27cedcd0b702d6787c54e42db9c50f13790b6e63cc73f8de7377c54394fe00f5e24f220f881c22db9822f1160f31162c6000000b58458002c623278bfc0d808b7cb1c1ae06c69baeecbb81b042bc2c6453e899c6980360028c0d8a303628c0d8a30aa00365ac022df8b5c00b180368c7cddc5ee03600116b963833c0d9d6f65bcbebaf9e27be9eb8698214e1630f078a5c89fe25f0d3006c28c06c28c06c0028c06c28c06c5181b1464a03601606c83648c059ab006c3cc0d805c1b35602b0160ac0582cc0d8b303635600d84581b5fd9ab00d8433568430360861ab03635658cd5c1b11606c459280d9ab0363db036016006c9180b35641b00d87981b00b46ac21c1b35602b0160ac0584303610c0d82cc0d8b3036000c02c01a5acb1801a8b180300b0060b182d658e0c71d47000180b00602c0180b00602c018058dd7373c53b803261cb18b5963891e23f87fe1f701600602c003096325ac0b18f9722401a51a610c00c2180302b0060d319b1a6006051610cef7895c018446e10e1ef03635606c08606c22c0dae5efad08628b895c0d82181b000605600d3160068d303600c9180324600c0d8030218034d600cb180303600c4598b11600c34c01815803086006a2c0d304365600c0d8074fd9470b83800ef751600de1851610c0181580308600c4bf84331610c6982181b00610c0181b4021801928d303635603651658c0d84581b08600610c0d9f2e00de1851600c0ac01834c62c69810c00c74dd93f2f8e895d45a13ef0c1dee851602181b08606d117843879d05181b448e02cc01b08b036400432227887c00b3006cb181b0862d622c343c10c06c008622c111f80013a5e84b81b481337bcdc700a0006c58c06c10c0d8b180d8b58006c043201b05981b0406b0360b3021801b02196301ac08606c000000000010c0004bb8000020a303616610c00d810cb181b11610c0da1ff0016600d8458036400043025bc28c0086877e1d708b043ee0004e93a11e06d204c050036086020bc06c0432006d21861886bc006d21a10e0003600630c01b01600602c01b2430103690c00d81348681300d845813006006c0188b02602d21806c90c0c300361860869c00da48604c0da4341fc0d8a34860001b11600c06c01830c006c00c61803602c00c058140d816b016320bf036743d9272f7e4f1c6981b08b003614606c28c0d9630b5828c0d8a3036058c05ac2c603622c0d88b0281b02c616b1160f8f546981b0a30365ac058c0d88b01b3c61e606c001e6006003678c0180b0060006c78c0001b00622c0d80b11606c0180d80b04678d04601b1e300d8f181e6006c3cc0d80079803622c01806c03cc00c00da3c608c0d9e300602c01832c0001b422e3ce0df06c61e642cdbf14be30c4cf0f31863631864b303cc61b63966d8c0c362709bc25e0f3042c88c30429e109bc25e0003cc0010b02301b02600000000c3003642c30c00d807982300d8021604c218132560400186200000d80060000000000d86b03600c06181b006c4c001b001ac000000d8036c6021270000f30216061803086000602c0180b00602c0180b000000018600c0d800580301600c0580301600c858c300b00602c01b6384de12f421f083a0d7833c901b189806980d83581b0d60006c0d606c8a60006d89c536260a00da0c300000201b7c6036000003580000000000000006c35801b23cc0d801a80d820c720bf3e301b000602c018010c018430060006c05801800580301600c0580301600d95c7300601206c48f303600d063be308619580308600c06c04300d80324600c9180311e60363cd406c831cf8c0003607980d97c6000145843145808606c10c00d802180d82180d810c0d80020d81b20d80da8b836a2c01b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := rdLv WT 10 53 0xc12006acc476090010e623b048019b191d8201885ad9825860311982400a4988ec12006207176090030f166090031078bb04801892b3055dd00311d9614480188ec12013c4c476090034c123b0480189015d82afe80188ec12006245d76090031db660900310edbb04801911b30403124165c2bb0403124f65d8201892760802ecc493b04030359330403101ac9d8201820c998201820924ec120062482cc0576090031250c100c49209760900176623b0480181ab304801820b30480182091d82400c414e16602bb048018829e1820189214eec1580623304802ab311d82400cd948ec15e2400c40b3015d82bc4801890c12006227d76090031243bb0560188165c2bb0560188f66d82b00c4760806249982b1880dd9820cb631198220760188ec1580622e97
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1250) (nx := stop_x_7) (rdH 157 8 11 5206 1194 0 0xc134b8f300396fc0d8032460118b90e39fd806c01848c0181b0064ac01963006003622c0188b07606c0189183b8e61a300018f300606c0192303600c48d0df00610c80308600c0598018001b08600c06c2183b03600c5980181b8b6123001805a68f97fc00e5b7951c48c8b6400e37f61bf6177256012300606c0181b00610c01a6b12300606c0188b01622c0181b01686f80303602c0d82460d182f2e000024645b1cee0061f3c35784ff250c2180b03600c2180303601600602c00309a1c06b0360000000021868c5984300025603582180303600002182cc008609580358000218c312318600b5cb30d1923312e5a5c8596b08b2160c31cde2e3c04590b04fe06188b2c60b58116085808b036246006cb5800163006e29868c91988f2d1e01a60361ac01b0d606c358001b03581b1a320d8267f1e606c79cb4e03648c123787b6003612307600364ac1d9637b60361e622c1d80d89183b8361a318872d0e48c0d87981b435c7b606c91a17e84320ec48c05981b166006c02cc06c2183b01b16606c59848c93600601699de5f7259f94fc0180590038ddd86dd85bc9183460167f010cf048c0580300b1cce0061f1c35384f7256c0048c0192b12300610c0181b1230069ac0181b01622c0188b01606c48c0581b085f848c0181b01610c0184301606c018b3123032d337cbde971e5970d6059a49746de14610c35ccb0d192330fe59dc06b00860b312b4cb01ac002181b033036133380d606c004300000d606c001660862560862560035800021800025600358000010c0d184ac00dccbe22c0d88b963c0923d1b380364ac34630ee59bc9181b08b218e03648c00002560006180b00d800c3016301b2d6000000f301606c00c30d180058c301610c80b08602c0d80b05602c1580d80b000000000030c01806c00c02c0196b06181b00622c0192b030c0b1800007980c30d18818600c21800180b00602c0180b00602c0000000001860000d3006c9580030c1ac30c1ac0030c01806c06b068c6186b000303600c0580303602c0180b00602c06c00000000030c00d80000008600001b04301b0430001b0000430036010c0006c010c00006c0b58000000d868c000c0000000001b11606c0196300364ac0000d843080000001b116001b0b580000d96300000001b0d1800580d8432000000000001b0085800000d834606c858001800000000006c9581b08580d8858000006c4580006c48c0d804a6e005ac01b9a61a324661bcb3380d6010c01b11606c4580360021801b0116006c000002181300000d82180d8218000d8000218000d84580d845800360000218006c48c0d804a5e005ac01b2561a3246619cb2f90b02d603642c000025606d2cc04064b30f30038d7e59880c000602c0180b2032598e5f395c5978031862778798c301600602e59880c05803377293ca3e0f318602c00d32793138619018030c3200c4580b11640602c85901900642c0188b20301680311602c458032c602e59820300618610192cc0188b0280c079801c6ae840600c85803966203000180b00602d2050186180300b1c9e7238b2700630c4e70f318602c00c05c53280c0180580337728bca1e0f318602c00d323930f80618406186203000000f31861018186203001580b05602c0000000030cdd8000186001802d630c42c01a0300630c0196300636310b0065ac01822c03f0ed678617c10b0065ac10b02611600605638fc00c22c08c0990b02622c133800941c000010b0a30c016b859c619f7f6b1cc2b957f2165ac22c85830c8aff011642c88b093fc0026072d606181b0022c3eee30cc27957702622c06c0980c3071b82bfc0022c0990b012f80186057705678004581321610018603608b00d8026070028c3005ae15f1867dbdabf308e55bc8596b08b2160c322bdc04590b222c24f7000981cb580c30022c3ece30cc1f956702608b026030c22c0996305678004581321602670030c1c5e0af70008b02642c04ae0030c0986b04580020018680c0d80300b0032527947c01e630d0180301600c05801864ac30c48c30c06c0f301b18602c00c0592b12f386181b20301b2c606c0188b02602c4581300658c0d80b03cc09a03404c1ac006c0592b18600c4581301680c6180d901818604cb180303622c018132c680c0d80300b0032517943c0079a40604c61a0300602c0180b50180018601b00601603607980d8c301600602c95861a5df1660000798c3101800ac06c0580361ac02c00d80b02b00d805806c00000c31630c3163003cc30c58c30c0590b00030c00300941c00b5804606c42c0192300606c0181b00610c01a6b10b00616b00858b580303604c0d807cfda9f0bbb8002162d608581308b00302b0061ac00c09806b02302610c0981b00610c0181b002612b0360127f80016b01b0f9b92b306e555c85816b01b216000004ac0d94598049ee0002d61ae1571667cbda97305e553c06b004311610c4584311610c458b5830b86b0010c16606c04580d606c00000002180d813036116043003608611604c2d61ac08604c0d8000010c22c10c22c10c22c10c22c006170d600000218130006001b0058000cdd801b000c01b0018001b01600181b01600c30c0000cb5803001b0060006c000c35803001b25600c01b11600c01b256006246000cdd801b000c01b000600b1c29e3e3e000301600c0580300b0061ac00c00d80b00301600c02c06c0005ac1862c600d0180318600c458016300642c58d2eb80321600c458b1a5cf03622c01c9de5ac58c0d8dd801b2d60000b180d8031300d301b0d600d86b0361ac000d81ac0d800608000d300360d600c9180303600d358358031160000000aa3800d30000d60060006c2180b03600c2180303601600600400d80000008600001b04301b0430001b0000430000d8218006c00086006c0000d01861800c01e6000600c300181b000602c0180b00602c0180b000602c0180b003006c00c4580192b00192300192b0000311600c0980196300606d01861800c007980080300061800300939c00b580021654fc00c02d608580b00601600c3580181300d604604c0580180b03600c9188580303600c2180303621600d358030000b580308b00606c0584300610c0581b0060b3036022c06b03600000000430045803580002181301b04308b026006c22c006b0000008604d14c6ec4530dd80b00680e527947c6ec8a6037243803469f1a3a5774ace03714c376000301600c0580301600c058dd914c32c00c000d80b00301637600c01b0065ac05c5300606c05a00c03637602c358dd90061ac0181b0061ac0586b037600c06c1bb2298039664dd80300b00680e517943c0d81376006e47f0068cfe3374ade957c06d06ec0186b00714c376000301600c0580301600c05a6ec3581376036032c00c000d80b00300360dd80d86ec00006d01800000006c1bb006c3760016008040000000d8c320318600b5803632165ac22c85830c41b8acf0116363030c4596300016b08b281b0933c58e1470367b5da5f304e549c06b00361ac0d86b03658c953c03581b00058c1a606c358140d8002c600d96b058d09f81b3d9ed2b981f2a3e1ac0b180d6006c3581b0d606c04aae16301ac0d800c06c1ac019bb00606c0196b0063130126380000698030360007b1da4f0c0b8000000000001ac018001b116000080d80000006b00000000d83580d83580001b006b001b) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1 ++ stop_d_8_2 ++ stop_d_8_3 ++ stop_d_8_4 ++ stop_d_8_5 ++ stop_d_8_6)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 437 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := rdLv WT 10 37 0xc12006205970aec1200623b0480188825d2db0480188ec100c49330480189276090031053bb0578900311d82b00c46609160188ec12006218976090031012bb048060c47609003101fbb0480099311c480188175942400c46530480188ec1200620217638480188ec1200621cf7608dba00623b048018808dd82400c4232e59d82400c476090031017bb04801881f5d8124480188ec12006203d76090031026bb0480188375d8214280188ec12006206f7609003102fbb04801881a5d82400c425eec12000a4c47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 437) (nx := stop_x_8) (rdH 157 8 9 3956 0 0 0x100c01a0f98f91f8bf87f7ee346403256b7f573a99dfdd27c030d1916e7bf35799fc91b279fd9231a320194fc85e31f13f92b1e73fb25648c9585b9231a324612b2c668cb59232d6134658c919631a32469ac234648c95840d192312b068c8064d196b0268cb19a32562464af3ff2ff21f15f0defbcb1813464ac48c95addd5bea5f7b748e834648d359238061a322bcf6e6a733b9236473db24690268c05372138c5c4ee4ac77cf6c9592325615e48c0d8918958196e000163006e01868c91a29cf5e01a60361ac01b0d606c358001b03581b2d6210002c606d358458c0d92b0816320b588b406c48c09581b2c606c95817ce00000416b1169ac0dc030d192344f9e9c858024096b256019606c658001b19606c6581b2cb35d796b966b6f2d75af47f2cd37f24e8973afb6363f16b6c65c756f966a5e96e7fe6fe3ae2d628e0ff0a76c72ccb1def7ef5c16b6c64a52d6518622d622e59b1fc2f7ef5c0000b588ba371869b791f4479d5c85b4f82d622db18b584590b061949c7ee22cc3c16b113808b21609f1164ac5ac459a31864ac459630005ac45a6b08b588b4958296b1164ac45940d820000b1851781b4d7c8ba21ce9e01a60361ac01b0d606c358001b03581b2562c606cd181b25606cb58800b181b4d611630364ac58c81b25606c9588b3462d622c958a30c58c184e02f3c00005ac08ba2718642e69e43c61a0b588b4d687f3a390b02d611642c18622d05ac4592b28f8fbc004590b04b88b2a29937bf7aeba72c714d6cf6beacfac72458e87e29a67e41d0ee73f62658d89a6371636265bf5678a6a2e95e7ce6ee50e78b189f83dc23d899514c21411632562c606cd181b25606cb58000001163036e4c16350b81b4cbc7fa1bce6e1acb181b62665f058c0da6b22c61a60361ac01b0d606c3581b0adc4be0b181b25640d92b003606b03634640301b2c603658c8f30363cd0364ac2c606c958393006e01868c8673979230361e606dc980d9238061a305981b166006c05981b16606c211a324658c0d85ac0d96303625606d358468c9192b1a3206c9581b2c732d658cb59634b58b196b51630055794ae7262c741f1cd30f1de85f387b2b2c62d658c3932dbaafc7350f5074a73d73cf36f2c62d658c393077843b2b2571cc9a3495c73092c624b58b1aabdc9a6b656beeaa6b656461d5256960d96b2c65acb1a5ac58cb5a8b18155e72602c64ae0d934692b836058c16b1632e4e81e0da5fe39d0ae70751658c5acb1b1783935df535a8b54d6a2cb5eaaf06d3fd3dd27cf1cefcd9cb18b59630e4c5dd2a4ad07383fa8b281b02d6002002c69ff0369778df4279bfc698313858c34c01b14606c5181b2c616b005181b14606c958b58b181b2562c62d62c62d600b18b58b18b588b2562d62c606c958a06c0b58000058c0d92b16316b0364ac5ac58c5ac01634fb81b4b7c6ba11cdee1ac00b182d62c6006c3581b0d606cb185ac02c60b581b25603581b55524be340026b4ef1db8c1c4ae4ac71cf8c9589ac9580100c95a6b8069ac12b45468d5555cd9a3249736c03037780c3e09ad468d539d25cebcd7cbfcabc93c87c6fce6c4dc01b9358409a38060d1a0193465ac09a32c668e0183468064ad554b18134700c1a34032564973688064ac006e70185c26b24690268c4ae0183468064df1d38bdc48e4ac6dce6c95802f4d648ca2c9b5552fae4d925f5a006df00c1e09acb4ea9f26d35d23ce5cd5cbbca9c8fc85c6bcfac4bc26b25726c9a3495c9b135963496b4a9637d658df5aefa6df4d641dd524ae2d934692b162d89acb16d4b5a58d2d6a9635554bc38b658de1afba58ca497868286df100026b2cfaa3c5b520be92b533d21ce3cd3cb9ca7c8dc83c69cf0c49c26b281b04000b1803600135800b186b006c3581b0d60006c0d606c958b181b346108001630365acb186b2562c640d92b03651864ac459a316b1164ac21002000016b022c358026b0d60b1826b0d308b06b1161ac4586b1161ac45a0b586b2560022c06b2c6b2d634cb58d34b58d32d68d30044e4c34c1421358432c6026b16326b165c21c6b23f8d1c2196b08634c0434d601382192b0864d18432571ad2a10d4b18430b58432c634c9ac218b1843256047210c958431a3095801b44581b116809006c95868c4923036116406c918000000844ac0d96312b0365ac225606cb189581b4d610012b068c012b03658c0d96b12b0230c0d8c340d92b1a303658c4ac34612b1200d92b068c12b0d19232406b0086004ac0d84303610c00d8010c0d940cb294358166528518430d68b3292035804399616610e6591dc4ace1c2189580d633e047c0df00f84312b16668c219a316604acb186b2d610cb586b2c642196308658c2ee10d3581dc8434d646f38708612b003688b03622d01200d849592e2c0d845901b7160805be0000044ad2c612b03696b044ac0d96312b0369ac2012b0869a34599a308700c8a095832c35a96b0d658c2196b086a58ca50d60599630c38432c64528518430d68b3290869ac0be10d3592035804302cce1ccdc8430cfc4acb5c10386b00218256006d11606c45a02401b092b259181b08b2036c8c00401970001700112b2c625606cb5844ac0d96312b0369ac204ac5036080000b1903652406b008734c03734c0d84340da10c0d963256002c606b803c218958b181b346108001630369ac22c606cb596303612b0360080016b01b092b2435816b01b0d600d86b0361ac0d9630000095842016b03616312b0369ac20144ac0d9a316b0364ac210020000005ac81b29210d05ac21a6b01ac021803610c0d8430360b181b25606cb192b036004304ac0d82000058c06c24ac900d301b0d6009581b43581b02c64ac58c0001c02561080058c4ac0da6b0812b1400da22c0d88b40d80726081b2920358043006d08606c21a06cb1806c2c64ac58c0d92b010c4ac0d9a303668c0d92b206d08681b421a58d03625ad03658c0d89581b4d604708681b4d610c58c0d84ac00da22c0d88b40d8072600d84959210c0d84580430412b03658c04ac0d858c0004225606cb181b0b589581b7264ac0da6b08012b003688b03622d01200d8026b01ac021820412b00369ac0004225606cb189581b2d6112b03658c4ac0da6b04ac0d940cb29435816648518430d64ac219a316668c2192b16695086a58c2196b0d65ac219630d68432c610cb190860a00109ac2189584302cd0864ac21a4ad086b010c26b0864ac9ac95843) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 37 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := rdLv WT 10 1 0x182400c46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 37) (nx := stop_x_9) (rdH 157 8 6 64 0 0 0x145806aaa5c9c0324b93580652494d69c9a6b2c0355554e4d2a6b) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6192467149693399088
def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 22) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127144__k13

theorem PEqualNP.Outside.V_meta_127144__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192467149693399088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192467149693399088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127144__k13.upper, PEqualNP.Outside.V_meta_127144__k13.lower⟩
