import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28369_aux

noncomputable section

inductive BT where
  | lf (l : List ℕ)
  | nd (a : BT) (k : ℕ) (b : BT)

inductive Tr where
  | lf (l : List (ℕ × List ℕ))
  | nd (a b : Tr)

def allB {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ ih => p a && ih) l

def anyB {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun a _ ih => p a || ih) l

def lcont (l : List ℕ) (d : ℕ) : Bool := List.rec false (fun a _ ih => Nat.beq a d || ih) l

def fltB {α : Type} (p : α → Bool) (l : List α) : List α := List.rec [] (fun a _ ih => cond (p a) (a :: ih) ih) l

def apd {α : Type} (l r : List α) : List α := List.rec r (fun a _ ih => a :: ih) l

def fm {α β : Type} (f : α → List β) (l : List α) : List β := List.rec [] (fun a _ ih => apd (f a) ih) l

def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ ih => f a :: ih) l

def len {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.add ih 1) l

def rng (k : ℕ) : List ℕ := Nat.rec [] (fun i ih => i :: ih) k

theorem allB_eq {α : Type} (p : α → Bool) (l : List α) : allB p l = l.all p := by
  induction l with
  | nil => rfl
  | cons a t ih => show (p a && allB p t) = _; rw [ih]; simp

theorem anyB_eq {α : Type} (p : α → Bool) (l : List α) : anyB p l = l.any p := by
  induction l with
  | nil => rfl
  | cons a t ih => show (p a || anyB p t) = _; rw [ih]; simp

theorem lcont_iff (l : List ℕ) (d : ℕ) : lcont l d = true ↔ d ∈ l := by
  induction l with
  | nil => simp [lcont]
  | cons a t ih =>
    show (Nat.beq a d || lcont t d) = true ↔ _
    rw [Bool.or_eq_true, ih, Nat.beq_eq]
    simp [eq_comm]

theorem fltB_eq {α : Type} (p : α → Bool) (l : List α) : fltB p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show cond (p a) (a :: fltB p t) (fltB p t) = _
    rw [ih, List.filter_cons]
    cases p a <;> rfl

theorem apd_eq {α : Type} (l r : List α) : apd l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons a t ih => show a :: apd t r = _; rw [ih]; rfl

theorem fm_eq {α β : Type} (f : α → List β) (l : List α) : fm f l = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih => show apd (f a) (fm f t) = _; rw [apd_eq, ih, List.flatMap_cons]

theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => show f a :: mp f t = _; rw [ih]; rfl

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => show Nat.add (len t) 1 = _; rw [ih]; rfl

theorem mem_rng (i k : ℕ) (h : i < k) : i ∈ rng k := by
  induction k with
  | zero => omega
  | succ k ih =>
    show i ∈ k :: rng k
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · subst h; exact List.mem_cons_self

theorem mem_rng' (i k : ℕ) (h : i ∈ rng k) : i < k := by
  induction k with
  | zero => simp [rng] at h
  | succ k ih =>
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ih h; omega
def cds (B F : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih q => cond (Nat.beq (Nat.mod q B) 0) [] (Nat.sub (Nat.mod q B) 1 :: ih (Nat.div q B))) F

def pk (B : ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun c _ ih => Nat.add (Nat.add c 1) (Nat.mul B ih)) l

theorem cds_len (B F q : ℕ) : (cds B F q).length ≤ F := by
  induction F generalizing q with
  | zero => exact Nat.le_refl 0
  | succ F ih =>
    show (cond (Nat.beq (Nat.mod q B) 0) [] (Nat.sub (Nat.mod q B) 1 :: cds B F (Nat.div q B))).length ≤ F + 1
    cases Nat.beq (Nat.mod q B) 0
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

theorem cds_ne (B F q : ℕ) (hF : 0 < F) (hq : q % B ≠ 0) : cds B F q ≠ [] := by
  obtain ⟨F, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  show cond (Nat.beq (Nat.mod q B) 0) [] (Nat.sub (Nat.mod q B) 1 :: cds B F (Nat.div q B)) ≠ []
  have : Nat.beq (Nat.mod q B) 0 = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; exact hq h
  rw [this]; simp

theorem cds_pk (B : ℕ) : ∀ (t : List ℕ) (F : ℕ), (∀ c ∈ t, c + 1 < B) → t.length ≤ F → cds B F (pk B t) = t := by
  intro t
  induction t with
  | nil =>
    intro F _ _
    cases F with
    | zero => rfl
    | succ F =>
      show cond (Nat.beq (Nat.mod 0 B) 0) [] (Nat.sub (Nat.mod 0 B) 1 :: cds B F (Nat.div 0 B)) = []
      rw [show Nat.mod 0 B = 0 from Nat.zero_mod B]; rfl
  | cons c t ih =>
    intro F hc hl
    obtain ⟨F, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by simp at hl; omega⟩
    have hcB : c + 1 < B := hc c List.mem_cons_self
    have hB : 0 < B := by omega
    have h1 : Nat.mod (pk B (c :: t)) B = c + 1 := by
      show (c + 1 + B * pk B t) % B = c + 1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcB]
    have h2 : Nat.div (pk B (c :: t)) B = pk B t := by
      show (c + 1 + B * pk B t) / B = pk B t
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hcB, Nat.zero_add]
    show cond (Nat.beq (Nat.mod (pk B (c :: t)) B) 0) [] (Nat.sub (Nat.mod (pk B (c :: t)) B) 1 :: cds B F (Nat.div (pk B (c :: t)) B)) = c :: t
    rw [h1, h2]
    have h3 : Nat.beq (c + 1) 0 = false := rfl
    rw [h3]
    show (c + 1 - 1) :: cds B F (pk B t) = c :: t
    rw [ih F (fun d hd => hc d (List.mem_cons_of_mem _ hd)) (by simp at hl; omega)]
    simp

def lconS (J : ℕ) (l : List ℕ) (d : ℕ) : Bool := List.rec false (fun a _ ih => Nat.beq (Nat.shiftRight a J) d || ih) l

def srch (J : ℕ) (t : BT) (d : ℕ) : Bool :=
  BT.rec (motive := fun _ => Bool) (fun l => lconS J l d) (fun _ k _ ia ib => cond (Nat.blt d k) ia ib) t

def elA (t : BT) : List ℕ → List ℕ :=
  BT.rec (motive := fun _ => List ℕ → List ℕ) (fun l acc => apd l acc) (fun _ _ _ ia ib acc => ia (ib acc)) t

def els (t : BT) : List ℕ := elA t []

theorem elA_eq (t : BT) : ∀ acc, elA t acc = elA t [] ++ acc := by
  induction t with
  | lf l => intro acc; show apd l acc = apd l [] ++ acc; rw [apd_eq, apd_eq]; simp
  | nd a k b iha ihb =>
    intro acc
    show elA a (elA b acc) = elA a (elA b []) ++ acc
    rw [iha (elA b acc), ihb acc, iha (elA b [])]; simp

theorem els_nd (a b : BT) (k : ℕ) : els (BT.nd a k b) = els a ++ els b := by
  show elA a (elA b []) = elA a [] ++ elA b []
  rw [elA_eq a]

theorem lconS_sound (J d : ℕ) (l : List ℕ) (h : lconS J l d = true) : ∃ e ∈ l, Nat.shiftRight e J = d := by
  induction l with
  | nil => exact absurd h (by simp [lconS])
  | cons a t ih =>
    change (Nat.beq (Nat.shiftRight a J) d || lconS J t d) = true at h
    rw [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨e, he, h⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem srch_sound (J d : ℕ) (t : BT) (h : srch J t d = true) : ∃ e ∈ els t, Nat.shiftRight e J = d := by
  induction t with
  | lf l =>
    have := lconS_sound J d l h
    simpa [els, elA, apd_eq] using this
  | nd a k b iha ihb =>
    change cond (Nat.blt d k) (srch J a d) (srch J b d) = true at h
    rw [els_nd]
    cases hk : Nat.blt d k
    · rw [hk] at h; obtain ⟨e, he, h⟩ := ihb h; exact ⟨e, List.mem_append_right _ he, h⟩
    · rw [hk] at h; obtain ⟨e, he, h⟩ := iha h; exact ⟨e, List.mem_append_left _ he, h⟩

def tlv (t : Tr) : List (ℕ × List ℕ) := Tr.rec (motive := fun _ => List (ℕ × List ℕ)) (fun l => l) (fun _ _ _ _ => []) t

def tl (t : Tr) : Tr := Tr.rec (motive := fun _ => Tr) (fun _ => Tr.lf []) (fun a _ _ _ => a) t

def tr (t : Tr) : Tr := Tr.rec (motive := fun _ => Tr) (fun _ => Tr.lf []) (fun _ b _ _ => b) t

def tb (k i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight k i) 1) 1

def mk (D : ℕ) : ℕ → List (ℕ × List ℕ) → Tr :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × List ℕ) → Tr) (fun _ es => Tr.lf es)
    (fun _ ih i es => Tr.nd (ih (Nat.add i 1) (fltB (fun e => !tb e.1 i) es))
      (ih (Nat.add i 1) (fltB (fun e => tb e.1 i) es))) D

def look (D : ℕ) : ℕ → Tr → ℕ → List (ℕ × List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → Tr → ℕ → List (ℕ × List ℕ)) (fun _ t _ => tlv t)
    (fun _ ih i t k => cond (tb k i) (ih (Nat.add i 1) (tr t) k) (ih (Nat.add i 1) (tl t) k)) D

theorem look_mk (D : ℕ) : ∀ (i : ℕ) (es : List (ℕ × List ℕ)) (e : ℕ × List ℕ), e ∈ es → e ∈ look D i (mk D i es) e.1 := by
  induction D with
  | zero => intro i es e h; exact h
  | succ D ih =>
    intro i es e h
    change e ∈ cond (tb e.1 i) (look D (Nat.add i 1) (mk D (Nat.add i 1) (fltB (fun e => tb e.1 i) es)) e.1)
      (look D (Nat.add i 1) (mk D (Nat.add i 1) (fltB (fun e => !tb e.1 i) es)) e.1)
    cases hb : tb e.1 i
    · apply ih; rw [fltB_eq, List.mem_filter]; exact ⟨h, by simp [hb]⟩
    · apply ih; rw [fltB_eq, List.mem_filter]; exact ⟨h, hb⟩

def allE (k : ℕ) (p : List ℕ → Bool) (l : List (ℕ × List ℕ)) : Bool :=
  List.rec true (fun e _ ih => (!Nat.beq e.1 k || p e.2) && ih) l

theorem allE_sound (k : ℕ) (p : List ℕ → Bool) (l : List (ℕ × List ℕ)) (h : allE k p l = true) (v : List ℕ)
    (hv : (k, v) ∈ l) : p v = true := by
  induction l with
  | nil => simp at hv
  | cons e t ih =>
    change ((!Nat.beq e.1 k || p e.2) && allE k p t) = true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hv with hv | hv
    · subst hv
      have h1 := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with h1 | h1
      · have : Nat.beq k k = true := Nat.beq_refl k
        rw [this] at h1; exact absurd h1 (by simp)
      · exact h1
    · exact ih h.2 hv

def vals (k : ℕ) (S : List (ℕ × List ℕ)) : List (List ℕ) :=
  List.rec [] (fun e _ ih => cond (Nat.beq e.1 k) (e.2 :: ih) ih) S

theorem vals_mem (k : ℕ) (S : List (ℕ × List ℕ)) (v : List ℕ) (h : (k, v) ∈ S) : v ∈ vals k S := by
  induction S with
  | nil => simp at h
  | cons e t ih =>
    change v ∈ cond (Nat.beq e.1 k) (e.2 :: vals k t) (vals k t)
    rcases List.mem_cons.1 h with h | h
    · subst h; rw [show Nat.beq k k = true from Nat.beq_refl k]; exact List.mem_cons_self
    · cases Nat.beq e.1 k
      · exact ih h
      · exact List.mem_cons_of_mem _ (ih h)

def bm (l : List ℕ) : ℕ := List.rec 0 (fun c _ ih => Nat.lor (Nat.shiftLeft 1 c) ih) l

def orAll (l : List (List ℕ)) : ℕ := List.rec 0 (fun a _ ih => Nat.lor (bm a) ih) l

theorem bm_bit (l : List ℕ) (i : ℕ) : Nat.testBit (bm l) i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bm]
  | cons c t ih =>
    show Nat.testBit (Nat.lor (Nat.shiftLeft 1 c) (bm t)) i = true ↔ _
    rw [show Nat.lor (Nat.shiftLeft 1 c) (bm t) = (1 <<< c) ||| bm t from rfl, Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    simp [eq_comm]

theorem orAll_bit (P : List (List ℕ)) (a : List ℕ) (ha : a ∈ P) (i : ℕ) (h : Nat.testBit (bm a) i = true) :
    Nat.testBit (orAll P) i = true := by
  induction P with
  | nil => simp at ha
  | cons b t ih =>
    show Nat.testBit (Nat.lor (bm b) (orAll t)) i = true
    rw [show Nat.lor (bm b) (orAll t) = bm b ||| orAll t from rfl, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 ha with ha | ha
    · subst ha; exact Or.inl h
    · exact Or.inr (ih ha)

theorem land0 (x y i : ℕ) (h : Nat.beq (Nat.land x y) 0 = true) (hx : Nat.testBit x i = true) (hy : Nat.testBit y i = true) : False := by
  rw [Nat.beq_eq] at h
  have : Nat.testBit (x &&& y) i = true := by rw [Nat.testBit_and, hx, hy]; rfl
  rw [show x &&& y = Nat.land x y from rfl, h, Nat.zero_testBit] at this
  exact absurd this (by simp)
def ptn (c : ℕ) : ℕ := cond (Nat.beq (Nat.mod c 2) 0) (Nat.add c 1) (Nat.sub c 1)

def dec (c : ℕ) : ℕ × Bool := (c / 2, decide (c % 2 = 0))

theorem dec_ptn (c : ℕ) : dec (ptn c) = ((dec c).1, !(dec c).2) := by
  unfold ptn dec
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have : Nat.beq (Nat.mod c 2) 0 = true := by rw [Nat.beq_eq]; exact h
    rw [this]; show ((c + 1) / 2, decide ((c + 1) % 2 = 0)) = _
    simp only [Prod.mk.injEq]; constructor
    · omega
    · simp [h]; omega
  · have : Nat.beq (Nat.mod c 2) 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; show ¬ c % 2 = 0; omega
    rw [this]; show ((c - 1) / 2, decide ((c - 1) % 2 = 0)) = _
    simp only [Prod.mk.injEq]; constructor
    · omega
    · simp [h]; omega

theorem dec_inj (c d : ℕ) (h : dec c = dec d) : c = d := by
  unfold dec at h
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  omega

def ins1 (c : ℕ) (l : List ℕ) : List ℕ := List.rec [c] (fun a t ih => cond (Nat.blt c a) (c :: a :: t) (a :: ih)) l

theorem ins1_perm (c : ℕ) (l : List ℕ) : (ins1 c l).Perm (c :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih =>
    change (cond (Nat.blt c a) (c :: a :: t) (a :: ins1 c t)).Perm (c :: a :: t)
    cases Nat.blt c a
    · exact (ih.cons a).trans (List.Perm.swap c a t)
    · exact List.Perm.refl _

def srt (a b : List ℕ) : List ℕ := List.rec b (fun c _ ih => ins1 c ih) a

theorem srt_perm (a b : List ℕ) : (srt a b).Perm (a ++ b) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons c t ih => exact (ins1_perm c (srt t b)).trans (ih.cons c)

def subs (l : List ℕ) : List (List ℕ) := List.rec [[]] (fun a _ ih => apd ih (mp (fun t => a :: t) ih)) l

theorem subs_sub (l : List ℕ) : ∀ t ∈ subs l, t.Sublist l := by
  induction l with
  | nil => intro t ht; simp [subs] at ht; subst ht; exact List.Sublist.slnil
  | cons a s ih =>
    intro t ht
    change t ∈ apd (subs s) (mp (fun t => a :: t) (subs s)) at ht
    rw [apd_eq, mp_eq, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨u, hu, rfl⟩
    · exact (ih t ht).cons a
    · exact (ih u hu).cons_cons a

def drop1 (l : List ℕ) : List (List ℕ) := List.rec [] (fun a t ih => t :: mp (fun u => a :: u) ih) l

theorem drop1_sub (l : List ℕ) : ∀ t ∈ drop1 l, t.Sublist l := by
  induction l with
  | nil => intro t ht; simp [drop1] at ht
  | cons a s ih =>
    intro t ht
    change t ∈ s :: mp (fun u => a :: u) (drop1 s) at ht
    rw [mp_eq, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩
    · exact (List.Sublist.refl t).cons a
    · exact (ih u hu).cons_cons a

def subsK (l : List ℕ) : ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun k => cond (Nat.beq k 0) [[]] [])
    (fun a _ ih k => cond (Nat.beq k 0) [[]] (apd (mp (fun u => a :: u) (ih (Nat.sub k 1))) (ih k))) l

theorem subsK_mem (T l : List ℕ) (h : T.Sublist l) : T ∈ subsK l T.length := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons a h ih =>
    rename_i T' s
    change T' ∈ cond (Nat.beq T'.length 0) [[]] (apd (mp (fun u => a :: u) (subsK s (Nat.sub T'.length 1))) (subsK s T'.length))
    cases hk : Nat.beq T'.length 0
    · simp only [Bool.cond_false]; rw [apd_eq, List.mem_append]; exact Or.inr ih
    · rw [Nat.beq_eq, List.length_eq_zero_iff] at hk; subst hk; exact List.mem_cons_self
  | cons_cons a h ih =>
    rename_i T' s
    change a :: T' ∈ cond (Nat.beq (T'.length + 1) 0) [[]] (apd (mp (fun u => a :: u) (subsK s (Nat.sub (T'.length + 1) 1))) (subsK s (T'.length + 1)))
    rw [show Nat.beq (T'.length + 1) 0 = false from rfl, Bool.cond_false, apd_eq, mp_eq, List.mem_append, List.mem_map]
    exact Or.inl ⟨T', by simpa using ih, rfl⟩

def incr (l : List ℕ) : Bool := List.rec true (fun a t ih => allB (fun b => Nat.blt a b) t && ih) l

theorem incr_sound (l : List ℕ) (h : incr l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    change (allB (fun b => Nat.blt a b) t && incr t) = true at h
    rw [Bool.and_eq_true, allB_eq, List.all_eq_true] at h
    refine List.Pairwise.cons (fun b hb => ?_) (ih h.2)
    have := h.1 b hb
    rw [Nat.blt_eq] at this; exact this

def wit (B J : ℕ) (L : BT) (s : List ℕ) : Bool :=
  srch J L (pk B s) || anyB (fun t => srch J L (pk B t)) (drop1 s) || anyB (fun t => srch J L (pk B t)) (subs s)

theorem wit_sound (B J : ℕ) (L : BT) (s : List ℕ) (h : wit B J L s = true) :
    ∃ t, t.Sublist s ∧ ∃ e ∈ els L, Nat.shiftRight e J = pk B t := by
  unfold wit at h
  rw [Bool.or_eq_true, Bool.or_eq_true, anyB_eq, anyB_eq, List.any_eq_true, List.any_eq_true] at h
  rcases h with (h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩
  · exact ⟨s, List.Sublist.refl s, srch_sound J _ L h⟩
  · exact ⟨t, drop1_sub s t ht, srch_sound J _ L h⟩
  · exact ⟨t, subs_sub s t ht, srch_sound J _ L h⟩

def Q (B J W : ℕ) (L : BT) (a v : List ℕ) : Bool :=
  (fun nw => Nat.ble (Nat.add W 1) (Nat.add (len a) (len nw)) || anyB (fun c => lcont a (ptn c)) nw ||
      wit B J L (srt a nw))
    (fltB (fun c => !lcont a c) v)

def GP (B J W : ℕ) (L : BT) (a b : List ℕ) : Prop :=
  (∃ c ∈ a ++ b, ptn c ∈ a ++ b) ∨ W + 1 ≤ (a.toFinset ∪ b.toFinset).card ∨
    ∃ e ∈ els L, ∀ c ∈ cds B W (Nat.shiftRight e J), c ∈ a ++ b

theorem GP_card (B J W : ℕ) (L : BT) (a b : List ℕ) (h : W + 1 ≤ (a.toFinset ∪ b.toFinset).card) : GP B J W L a b :=
  Or.inr (Or.inl h)

theorem Q_sound (B J W : ℕ) (L : BT) (a v b : List ℕ) (ha : a.Nodup) (hv : v.Nodup) (hvb : ∀ c ∈ v, c ∈ b)
    (hB : ∀ c ∈ a ++ b, c + 1 < B) (h : Q B J W L a v = true) : GP B J W L a b := by
  unfold Q at h
  rw [fltB_eq] at h
  simp only at h
  generalize hnw : v.filter (fun c => !lcont a c) = nw at h
  have hn1 : ∀ c ∈ nw, c ∈ v ∧ c ∉ a := by
    intro c hc
    rw [← hnw, List.mem_filter] at hc
    refine ⟨hc.1, fun hca => ?_⟩
    have := (lcont_iff a c).2 hca
    rw [this] at hc; exact absurd hc.2 (by simp)
  have hnd : (a ++ nw).Nodup := by
    refine List.Nodup.append ha (hnw ▸ hv.filter _) ?_
    intro c hca hcn; exact (hn1 c hcn).2 hca
  have hsub : ∀ c ∈ a ++ nw, c ∈ a ++ b := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (hvb c (hn1 c hc).1)
  by_cases hw : W + 1 ≤ a.length + nw.length
  · right; left
    have h1 : (a ++ nw).toFinset.card = a.length + nw.length := by
      rw [List.toFinset_card_of_nodup hnd, List.length_append]
    have h2 : (a ++ nw).toFinset ⊆ a.toFinset ∪ b.toFinset := by
      intro c hc
      rw [List.mem_toFinset] at hc
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      exact List.mem_append.1 (hsub c hc)
    have := Finset.card_le_card h2
    omega
  · have hf : Nat.ble (Nat.add W 1) (Nat.add (len a) (len nw)) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq, len_eq, len_eq]; exact hw
    rw [hf, Bool.false_or, Bool.or_eq_true, anyB_eq, List.any_eq_true] at h
    rcases h with ⟨c, hc, hca⟩ | h
    · left
      exact ⟨c, List.mem_append_right _ (hvb c (hn1 c hc).1), List.mem_append_left _ ((lcont_iff a _).1 hca)⟩
    · right; right
      obtain ⟨t, hts, e, he, hek⟩ := wit_sound B J L _ h
      have hp := srt_perm a nw
      have htm : ∀ c ∈ t, c ∈ a ++ nw := fun c hc => hp.subset (hts.subset hc)
      refine ⟨e, he, fun c hc => ?_⟩
      rw [hek, cds_pk B t W (fun c hc => hB c (hsub c (htm c hc)))] at hc
      · exact hsub c (htm c hc)
      · have := hts.length_le
        rw [hp.length_eq, List.length_append] at this
        omega
def kT (B x : ℕ) (T : List ℕ) : ℕ := Nat.add (Nat.mul 3 (Nat.add x (Nat.mul B (pk B T)))) 2

def pr1 (B J W : ℕ) (L : BT) (Pa Nb : List (List ℕ)) : Bool :=
  cond (Nat.ble (len Pa) (len Nb))
    ((fun M => allB (fun v => Nat.beq (Nat.land (bm v) M) 0 ||
        allB (fun a => Nat.beq (Nat.land (bm a) (bm v)) 0 || Q B J W L a v) Pa) Nb) (orAll Pa))
    ((fun M => allB (fun a => Nat.beq (Nat.land (bm a) M) 0 ||
        allB (fun v => Nat.beq (Nat.land (bm a) (bm v)) 0 || Q B J W L a v) Nb) Pa) (orAll Nb))

def chkAB (B J W D : ℕ) (L : BT) (Tm : Tr) (x asz bsz : ℕ) (Pa Nb : List (List ℕ)) : Bool :=
  cond (Nat.ble (Nat.add asz bsz) W) (allB (fun a => allB (Q B J W L a) Nb) Pa)
    (cond (Nat.beq (Nat.add asz bsz) (Nat.add W 1)) (pr1 B J W L Pa Nb)
      (allB (fun a => allB (fun T => allE (kT B x T) (Q B J W L a) (look D 0 Tm (kT B x T)))
        (subsK a (Nat.sub (Nat.add asz bsz) W))) Pa))

theorem card_disj (a b : List ℕ) (ha : a.Nodup) (hb : b.Nodup) (hd : ∀ c ∈ a, c ∈ b → False) :
    (a.toFinset ∪ b.toFinset).card = a.length + b.length := by
  rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hb]
  rw [Finset.disjoint_left]; intro c h1 h2
  exact hd c (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2)

theorem disj_of_land (a b : List ℕ) (h : Nat.beq (Nat.land (bm a) (bm b)) 0 = true) : ∀ c ∈ a, c ∈ b → False :=
  fun c ha hb => land0 _ _ c h ((bm_bit a c).2 ha) ((bm_bit b c).2 hb)

theorem common_sub (a b : List ℕ) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (s : ℕ)
    (hs : (a.toFinset ∪ b.toFinset).card + s ≤ a.length + b.length) :
    ∃ T : List ℕ, T.Sublist a ∧ T.Sublist b ∧ T.length = s := by
  let I := a.filter (fun c => decide (c ∈ b))
  have hIa : I.Sublist a := List.filter_sublist
  have hIp : I.Pairwise (· < ·) := ha.sublist hIa
  have hIb : I.Sublist b := by
    have hsub : I ⊆ b := fun c hc => by simpa using (List.mem_filter.1 hc).2
    have hp : I.Subperm b := List.subperm_of_subset hIp.nodup hsub
    exact List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) hp (hIp.imp le_of_lt) (hb.imp le_of_lt)
  have hIl : I.length = (a.toFinset ∩ b.toFinset).card := by
    rw [← List.toFinset_card_of_nodup hIp.nodup]
    congr 1
    ext c; simp [I]
  have h1 := Finset.card_union_add_card_inter a.toFinset b.toFinset
  rw [List.toFinset_card_of_nodup ha.nodup, List.toFinset_card_of_nodup hb.nodup] at h1
  have key : s ≤ I.length := by rw [hIl]; omega
  refine ⟨I.take s, (List.take_sublist _ _).trans hIa, (List.take_sublist _ _).trans hIb, ?_⟩
  rw [List.length_take]; omega

theorem chkAB_sound (B J W D : ℕ) (L : BT) (Tm : Tr) (x : ℕ) (Pa Nb : List (List ℕ)) (a b : List ℕ)
    (h : chkAB B J W D L Tm x a.length b.length Pa Nb = true) (haP : a ∈ Pa) (hbN : b ∈ Nb)
    (hal : a.length < W) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hB : ∀ c ∈ a ++ b, c + 1 < B)
    (hT : ∀ s, 2 ≤ s → s < b.length → ∀ T ∈ subsK b s,
      (kT B x T, fltB (fun d => !lcont T d) b) ∈ look D 0 Tm (kT B x T)) : GP B J W L a b := by
  unfold chkAB at h
  by_cases h1 : a.length + b.length ≤ W
  · rw [show Nat.ble (Nat.add a.length b.length) W = true from by rw [Nat.ble_eq]; exact h1] at h
    simp only [Bool.cond_true, allB_eq, List.all_eq_true] at h
    exact Q_sound B J W L a b b ha.nodup hb.nodup (fun c hc => hc) hB (h a haP b hbN)
  rw [show Nat.ble (Nat.add a.length b.length) W = false from by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h1,
    Bool.cond_false] at h
  by_cases h2 : a.length + b.length = W + 1
  · rw [show Nat.beq (Nat.add a.length b.length) (Nat.add W 1) = true from by rw [Nat.beq_eq]; exact h2, Bool.cond_true] at h
    by_cases hd : ∀ c ∈ a, c ∈ b → False
    · exact GP_card B J W L a b (by rw [card_disj a b ha.nodup hb.nodup hd]; omega)
    obtain ⟨c, hca, hcb⟩ : ∃ c ∈ a, c ∈ b := by
      by_contra hn; exact hd (fun c h1 h2 => hn ⟨c, h1, h2⟩)
    have hQ : Q B J W L a b = true := by
      unfold pr1 at h
      cases hle : Nat.ble (len Pa) (len Nb)
      · rw [hle, Bool.cond_false] at h
        simp only [allB_eq, List.all_eq_true, Bool.or_eq_true] at h
        rcases h a haP with h3 | h3
        · exact absurd (land0 _ _ c h3 ((bm_bit a c).2 hca) (orAll_bit Nb b hbN c ((bm_bit b c).2 hcb))) id
        rcases h3 b hbN with h4 | h4
        · exact absurd (disj_of_land a b h4 c hca hcb) id
        · exact h4
      · rw [hle, Bool.cond_true] at h
        simp only [allB_eq, List.all_eq_true, Bool.or_eq_true] at h
        rcases h b hbN with h3 | h3
        · exact absurd (land0 _ _ c h3 ((bm_bit b c).2 hcb) (orAll_bit Pa a haP c ((bm_bit a c).2 hca))) id
        rcases h3 a haP with h4 | h4
        · exact absurd (disj_of_land a b h4 c hca hcb) id
        · exact h4
    exact Q_sound B J W L a b b ha.nodup hb.nodup (fun c hc => hc) hB hQ
  rw [show Nat.beq (Nat.add a.length b.length) (Nat.add W 1) = false from by
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h2, Bool.cond_false] at h
  by_cases hc : W + 1 ≤ (a.toFinset ∪ b.toFinset).card
  · exact GP_card B J W L a b hc
  replace hc : (a.toFinset ∪ b.toFinset).card ≤ W := by omega
  obtain ⟨T, hTa, hTb, hTl⟩ := common_sub a b ha hb (a.length + b.length - W) (by omega)
  simp only [allB_eq, List.all_eq_true] at h
  have hTm : T ∈ subsK a (a.length + b.length - W) := by
    have := subsK_mem T a hTa; rw [hTl] at this; exact this
  have hTm' : T ∈ subsK b (a.length + b.length - W) := by
    have := subsK_mem T b hTb; rw [hTl] at this; exact this
  have hQ := allE_sound _ _ _ (h a haP T hTm) _ (hT (a.length + b.length - W) (by omega) (by omega) T hTm')
  refine Q_sound B J W L a _ b ha.nodup ?_ ?_ hB hQ
  · rw [fltB_eq]; exact hb.nodup.filter _
  · intro c hc; rw [fltB_eq, List.mem_filter] at hc; exact hc.1
def chkX (B J W D : ℕ) (L : BT) (PA : List (ℕ × List ℕ)) (Tm : Tr) (x : ℕ) : Bool :=
  (fun P N => (fun Ns => allB (fun asz => (fun Pa => allB (fun nb => chkAB B J W D L Tm x asz nb.1 Pa nb.2) Ns)
        (fltB (fun a => Nat.beq (len a) asz) P)) (rng W))
      (mp (fun k => (k, fltB (fun v => Nat.beq (len v) k) N)) (rng W)))
    (vals (Nat.mul 3 x) PA) (vals (Nat.add (Nat.mul 3 x) 1) PA)

theorem chkX_sound (B J W D : ℕ) (L : BT) (PA : List (ℕ × List ℕ)) (Tm : Tr) (x : ℕ) (a b : List ℕ)
    (h : chkX B J W D L PA Tm x = true) (haP : a ∈ vals (Nat.mul 3 x) PA) (hbN : b ∈ vals (Nat.add (Nat.mul 3 x) 1) PA)
    (hal : a.length < W) (hbl : b.length < W) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hB : ∀ c ∈ a ++ b, c + 1 < B)
    (hT : ∀ s, 2 ≤ s → s < b.length → ∀ T ∈ subsK b s,
      (kT B x T, fltB (fun d => !lcont T d) b) ∈ look D 0 Tm (kT B x T)) : GP B J W L a b := by
  unfold chkX at h
  simp only [allB_eq, List.all_eq_true, mp_eq, List.mem_map] at h
  have := h a.length (mem_rng _ _ hal) (b.length, fltB (fun v => Nat.beq (len v) b.length) (vals (Nat.add (Nat.mul 3 x) 1) PA))
    ⟨b.length, mem_rng _ _ hbl, rfl⟩
  refine chkAB_sound B J W D L Tm x _ _ a b this ?_ ?_ hal ha hb hB hT
  · rw [fltB_eq, List.mem_filter, len_eq]; exact ⟨haP, Nat.beq_refl _⟩
  · rw [fltB_eq, List.mem_filter, len_eq]; exact ⟨hbN, Nat.beq_refl _⟩

def entC (B c : ℕ) (b : List ℕ) : List (ℕ × List ℕ) :=
  (fun x bp => cond (Nat.beq (Nat.mod c 2) 0) [(Nat.mul 3 x, bp)]
     ((Nat.add (Nat.mul 3 x) 1, bp) :: fm (fun s => mp (fun T => (kT B x T, fltB (fun d => !lcont T d) bp)) (subsK bp s))
        (fltB (fun s => Nat.ble 2 s) (rng (len bp)))))
  (Nat.div c 2) (fltB (fun d => !Nat.beq d c) b)

def ent (B lo hi : ℕ) (b : List ℕ) : List (ℕ × List ℕ) :=
  fm (fun c => cond (Nat.ble lo c && Nat.blt c hi) (entC B c b) []) b

def strm (B W J j cx : ℕ) (L : BT) : List (ℕ × List ℕ) :=
  fm (fun e => cond (tb e j) (ent B (Nat.mul 2 (Nat.mul j cx)) (Nat.mul 2 (Nat.add (Nat.mul j cx) cx))
    (cds B W (Nat.shiftRight e J))) []) (els L)

def forR (f : ℕ → Bool) (x0 : ℕ) (cx : ℕ) : Bool := Nat.rec true (fun i ih => f (Nat.add x0 i) && ih) cx

theorem forR_sound (f : ℕ → Bool) (x0 cx : ℕ) (h : forR f x0 cx = true) : ∀ i < cx, f (x0 + i) = true := by
  induction cx with
  | zero => intro i hi; omega
  | succ k ih =>
    change (f (Nat.add x0 k) && forR f x0 k) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact ih h.2 i hi
    · subst hi; exact h.1

def chunk (B J W D : ℕ) (L : BT) (j cx : ℕ) : Bool :=
  (fun S => (fun PA Tm => forR (chkX B J W D L PA Tm) (Nat.mul j cx) cx)
      (fltB (fun e => !Nat.beq (Nat.mod e.1 3) 2) S) (mk D 0 (fltB (fun e => Nat.beq (Nat.mod e.1 3) 2) S)))
   (strm B W J j cx L)

def gchk (B W J n cx : ℕ) (L : BT) : Bool :=
  allB (fun e => (fun b => !Nat.beq (Nat.mod (Nat.shiftRight e J) B) 0 && incr b &&
      allB (fun c => Nat.blt c (Nat.mul 2 n) && tb e (Nat.div c (Nat.mul 2 cx))) b) (cds B W (Nat.shiftRight e J)))
    (els L)

theorem gchk_sound (B W J n cx : ℕ) (L : BT) (h : gchk B W J n cx L = true) (e : ℕ) (he : e ∈ els L) :
    Nat.shiftRight e J % B ≠ 0 ∧ (cds B W (Nat.shiftRight e J)).Pairwise (· < ·) ∧
      ∀ c ∈ cds B W (Nat.shiftRight e J), c < 2 * n ∧ tb e (c / (2 * cx)) = true := by
  unfold gchk at h
  rw [allB_eq, List.all_eq_true] at h
  have h := h e he
  simp only [Bool.and_eq_true, Bool.not_eq_true', allB_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, incr_sound _ h2, fun c hc => ?_⟩
  · intro h0; rw [show Nat.mod (Nat.shiftRight e J) B = Nat.shiftRight e J % B from rfl, h0] at h1
    exact absurd h1 (by decide)
  · have := h3 c hc
    refine ⟨?_, this.2⟩
    have h4 := this.1; rw [Nat.blt_eq] at h4; exact h4

def GX (B J W : ℕ) (L : BT) (x : ℕ) : Prop := ∀ e1 ∈ els L, ∀ e2 ∈ els L,
  2 * x ∈ cds B W (Nat.shiftRight e1 J) → 2 * x + 1 ∈ cds B W (Nat.shiftRight e2 J) →
  GP B J W L ((cds B W (Nat.shiftRight e1 J)).filter (fun d => !Nat.beq d (2 * x)))
    ((cds B W (Nat.shiftRight e2 J)).filter (fun d => !Nat.beq d (2 * x + 1)))

theorem entC_pos (B x : ℕ) (b : List ℕ) :
    entC B (2 * x) b = [(Nat.mul 3 x, fltB (fun d => !Nat.beq d (2 * x)) b)] := by
  unfold entC
  rw [show Nat.div (2 * x) 2 = x by show 2 * x / 2 = x; omega,
    show Nat.beq (Nat.mod (2 * x) 2) 0 = true by rw [Nat.beq_eq]; show 2 * x % 2 = 0; omega]
  rfl

theorem entC_neg (B x : ℕ) (b : List ℕ) :
    entC B (2 * x + 1) b = (Nat.add (Nat.mul 3 x) 1, fltB (fun d => !Nat.beq d (2 * x + 1)) b) ::
      fm (fun s => mp (fun T => (kT B x T, fltB (fun d => !lcont T d) (fltB (fun d => !Nat.beq d (2 * x + 1)) b)))
          (subsK (fltB (fun d => !Nat.beq d (2 * x + 1)) b) s))
        (fltB (fun s => Nat.ble 2 s) (rng (len (fltB (fun d => !Nat.beq d (2 * x + 1)) b)))) := by
  unfold entC
  rw [show Nat.div (2 * x + 1) 2 = x by show (2 * x + 1) / 2 = x; omega,
    show Nat.beq (Nat.mod (2 * x + 1) 2) 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; show ¬ (2 * x + 1) % 2 = 0; omega]
  rfl

theorem strm_mem (B W J j cx : ℕ) (L : BT) (e : ℕ) (he : e ∈ els L) (htb : tb e j = true) (c : ℕ)
    (hc : c ∈ cds B W (Nat.shiftRight e J)) (h1 : 2 * (j * cx) ≤ c) (h2 : c < 2 * (j * cx + cx)) (y : ℕ × List ℕ)
    (hy : y ∈ entC B c (cds B W (Nat.shiftRight e J))) : y ∈ strm B W J j cx L := by
  unfold strm
  rw [fm_eq, List.mem_flatMap]
  refine ⟨e, he, ?_⟩
  rw [htb, Bool.cond_true]
  unfold ent
  rw [fm_eq, List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  have : (Nat.ble (Nat.mul 2 (Nat.mul j cx)) c && Nat.blt c (Nat.mul 2 (Nat.add (Nat.mul j cx) cx))) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨h1, h2⟩
  rw [this, Bool.cond_true]; exact hy

theorem m3a (x : ℕ) : (!Nat.beq (Nat.mod (Nat.mul 3 x) 3) 2) = true := by
  rw [show Nat.mod (Nat.mul 3 x) 3 = 0 by show 3 * x % 3 = 0; omega]; rfl

theorem m3b (x : ℕ) : (!Nat.beq (Nat.mod (Nat.add (Nat.mul 3 x) 1) 3) 2) = true := by
  rw [show Nat.mod (Nat.add (Nat.mul 3 x) 1) 3 = 1 by show (3 * x + 1) % 3 = 1; omega]; rfl

theorem m3c (B x : ℕ) (T : List ℕ) : Nat.beq (Nat.mod (kT B x T) 3) 2 = true := by
  unfold kT
  rw [show Nat.mod (Nat.add (Nat.mul 3 (Nat.add x (Nat.mul B (pk B T)))) 2) 3 = 2 by
    show (3 * (x + B * pk B T) + 2) % 3 = 2; omega]; rfl

theorem chunk_sound (B J W D n cx j : ℕ) (L : BT) (hg : gchk B W J n cx L = true) (hBn : 2 * n < B)
    (hc : chunk B J W D L j cx = true) (x : ℕ) (hx1 : j * cx ≤ x) (hx2 : x < j * cx + cx) : GX B J W L x := by
  intro e1 he1 e2 he2 h1 h2
  obtain ⟨-, hp1, hc1⟩ := gchk_sound B W J n cx L hg e1 he1
  obtain ⟨-, hp2, hc2⟩ := gchk_sound B W J n cx L hg e2 he2
  have hcx : 0 < cx := by omega
  have hj1 : 2 * x / (2 * cx) = j := by
    rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    exact Nat.div_eq_of_lt_le hx1 (by rw [Nat.succ_mul]; omega)
  have hj2 : (2 * x + 1) / (2 * cx) = j := by
    rw [← Nat.div_div_eq_div_mul, show (2 * x + 1) / 2 = x by omega]
    exact Nat.div_eq_of_lt_le hx1 (by rw [Nat.succ_mul]; omega)
  have ht1 : tb e1 j = true := by have := (hc1 _ h1).2; rwa [hj1] at this
  have ht2 : tb e2 j = true := by have := (hc2 _ h2).2; rwa [hj2] at this
  have hS1 := strm_mem B W J j cx L e1 he1 ht1 _ h1 (by omega) (by omega) _ (by rw [entC_pos]; exact List.mem_cons_self)
  have hS2 := strm_mem B W J j cx L e2 he2 ht2 _ h2 (by omega) (by omega) _ (by rw [entC_neg]; exact List.mem_cons_self)
  have hS3 : ∀ s, 2 ≤ s → s < (fltB (fun d => !Nat.beq d (2 * x + 1)) (cds B W (Nat.shiftRight e2 J))).length →
      ∀ T ∈ subsK (fltB (fun d => !Nat.beq d (2 * x + 1)) (cds B W (Nat.shiftRight e2 J))) s,
      (kT B x T, fltB (fun d => !lcont T d) (fltB (fun d => !Nat.beq d (2 * x + 1)) (cds B W (Nat.shiftRight e2 J)))) ∈ strm B W J j cx L := by
    intro s hs1 hs2 T hT
    refine strm_mem B W J j cx L e2 he2 ht2 _ h2 (by omega) (by omega) _ ?_
    rw [entC_neg]
    refine List.mem_cons_of_mem _ ?_
    rw [fm_eq, List.mem_flatMap]
    refine ⟨s, ?_, ?_⟩
    · rw [fltB_eq, List.mem_filter, len_eq]; exact ⟨mem_rng _ _ hs2, by rw [Nat.ble_eq]; exact hs1⟩
    · rw [mp_eq, List.mem_map]; exact ⟨T, hT, rfl⟩
  unfold chunk at hc
  simp only at hc
  have hX := forR_sound _ _ _ hc (x - j * cx) (by omega)
  rw [show Nat.mul j cx + (x - j * cx) = x by show j * cx + (x - j * cx) = x; omega] at hX
  have hbn : ∀ (l : List ℕ) (c : ℕ), l.Pairwise (· < ·) → c ∈ l → (l.filter (fun d => !Nat.beq d c)).length < l.length := by
    intro l c _ hc
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨c, hc, by simp [Nat.beq_refl]⟩
  rw [fltB_eq] at hS1 hS2 hS3
  refine chkX_sound B J W D L _ _ x _ _ hX ?_ ?_ ?_ ?_ (hp1.filter _) (hp2.filter _) ?_ ?_
  · apply vals_mem; rw [fltB_eq, List.mem_filter]; exact ⟨hS1, m3a x⟩
  · apply vals_mem; rw [fltB_eq, List.mem_filter]; exact ⟨hS2, m3b x⟩
  · have := hbn _ _ hp1 h1; have := cds_len B W (Nat.shiftRight e1 J); omega
  · have := hbn _ _ hp2 h2; have := cds_len B W (Nat.shiftRight e2 J); omega
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · have := (hc1 c (List.mem_filter.1 hc).1).1; omega
    · have := (hc2 c (List.mem_filter.1 hc).1).1; omega
  · intro s hs1 hs2 T hT
    apply look_mk
    rw [fltB_eq, List.mem_filter]
    refine ⟨?_, m3c B x T⟩
    exact hS3 s hs1 hs2 T hT
def R (B J W : ℕ) (L : BT) (C : Finset (ℕ × Bool)) : Prop :=
  ∃ e ∈ els L, ∀ c ∈ cds B W (Nat.shiftRight e J), dec c ∈ C

theorem dec_eq_iff (c x : ℕ) (b : Bool) : dec c = (x, b) ↔ c = 2 * x + cond b 0 1 := by
  unfold dec
  cases b <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.cond_true,
    Bool.cond_false] <;> omega

theorem closure (B J W n cx : ℕ) (L : BT) (hg : gchk B W J n cx L = true) (hGX : ∀ x < n, GX B J W L x) :
    ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R B J W L C1 → R B J W L C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ W →
      R B J W L (C1.erase (x, true) ∪ C2.erase (x, false)) := by
  intro C1 C2 x ⟨e1, he1, h1⟩ ⟨e2, he2, h2⟩ _ _ hnt hcard
  have hA : ∀ c ∈ cds B W (Nat.shiftRight e1 J), c ≠ 2 * x → dec c ∈ C1.erase (x, true) ∪ C2.erase (x, false) := by
    intro c hc hne
    refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hne ?_, h1 c hc⟩)
    have := (dec_eq_iff c x true).1 h; simpa using this
  have hB : ∀ c ∈ cds B W (Nat.shiftRight e2 J), c ≠ 2 * x + 1 →
      dec c ∈ C1.erase (x, true) ∪ C2.erase (x, false) := by
    intro c hc hne
    refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨fun h => hne ?_, h2 c hc⟩)
    have := (dec_eq_iff c x false).1 h; simpa using this
  by_cases ha : 2 * x ∈ cds B W (Nat.shiftRight e1 J)
  swap
  · exact ⟨e1, he1, fun c hc => hA c hc (fun h => ha (h ▸ hc))⟩
  by_cases hb : 2 * x + 1 ∈ cds B W (Nat.shiftRight e2 J)
  swap
  · exact ⟨e2, he2, fun c hc => hB c hc (fun h => hb (h ▸ hc))⟩
  have hx : x < n := by
    have := ((gchk_sound B W J n cx L hg e1 he1).2.2 _ ha).1; omega
  have hres : ∀ c ∈ (cds B W (Nat.shiftRight e1 J)).filter (fun d => !Nat.beq d (2 * x)) ++
      (cds B W (Nat.shiftRight e2 J)).filter (fun d => !Nat.beq d (2 * x + 1)),
      dec c ∈ C1.erase (x, true) ∪ C2.erase (x, false) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at hc
      exact hA c hc.1 hc.2
    · rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at hc
      exact hB c hc.1 hc.2
  rcases hGX x hx e1 he1 e2 he2 ha hb with ⟨c, hc, hpc⟩ | hcd | ⟨e, he, hw⟩
  · exfalso; apply hnt
    have h3 := hres c hc
    have h4 := hres _ hpc
    rw [dec_ptn] at h4
    unfold dec at h3 h4
    cases hm : decide (c % 2 = 0)
    · rw [hm] at h3 h4; exact ⟨c / 2, h4, h3⟩
    · rw [hm] at h3 h4; exact ⟨c / 2, h3, h4⟩
  · exfalso
    have hsub : ((((cds B W (Nat.shiftRight e1 J)).filter (fun d => !Nat.beq d (2 * x))).toFinset ∪
        ((cds B W (Nat.shiftRight e2 J)).filter (fun d => !Nat.beq d (2 * x + 1))).toFinset).image dec) ⊆
        C1.erase (x, true) ∪ C2.erase (x, false) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hc
      exact hres c (List.mem_append.2 hc)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun c d h => dec_inj c d h)] at this
    omega
  · exact ⟨e, he, fun c hc => hres c (hw c hc)⟩

theorem notR0 (B J W n cx : ℕ) (L : BT) (hg : gchk B W J n cx L = true) (hW : 0 < W) : ¬ R B J W L ∅ := by
  rintro ⟨e, he, h⟩
  have := cds_ne B W _ hW (gchk_sound B W J n cx L hg e he).1
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ this
  exact absurd (h c hc) (Finset.notMem_empty _)

theorem allGX (B J W D n cx NJ : ℕ) (L : BT) (hg : gchk B W J n cx L = true) (hBn : 2 * n < B)
    (hn : n ≤ NJ * cx) (hch : ∀ j < NJ, chunk B J W D L j cx = true) : ∀ x < n, GX B J W L x := by
  intro x hx
  have hcx : 0 < cx := by
    rcases Nat.eq_zero_or_pos cx with h | h
    · subst h; omega
    · exact h
  have hj : x / cx < NJ := (Nat.div_lt_iff_lt_mul hcx).2 (by omega)
  refine chunk_sound B J W D n cx (x / cx) L hg hBn (hch _ hj) x (Nat.div_mul_le_self x cx) ?_
  have := Nat.lt_div_mul_add (a := x) hcx
  omega

def ClsG : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def axU (B W J : ℕ) (L : BT) (h c0 : ℕ) : Bool := srch J L h && allB (fun c => Nat.beq c c0) (cds B W h)

def ax1 (B W J : ℕ) (L : BT) (N : List (List ℕ)) (w h : ℕ) : Bool :=
  srch J L h && allB (fun c => Nat.beq c (Nat.add (Nat.mul 2 w) 1) ||
    (Nat.beq (Nat.mod c 2) 0 && lcont (N.getD w []) (Nat.div c 2))) (cds B W h)

def ax2 (B W J : ℕ) (L : BT) (N : List (List ℕ)) (w h : ℕ) : Bool :=
  srch J L h && allB (fun c => Nat.beq c (Nat.mul 2 w) ||
    (Nat.beq (Nat.mod c 2) 1 && lcont (N.getD w []) (Nat.div c 2))) (cds B W h)

def axChk (B W J : ℕ) (L : BT) (N : List (List ℕ)) (s t hs ht : ℕ) (H1 H2 : List ℕ) : Bool :=
  axU B W J L hs (Nat.mul 2 s) && axU B W J L ht (Nat.add (Nat.mul 2 t) 1) &&
    allB (fun w => ax1 B W J L N w (H1.getD w 0) && ax2 B W J L N w (H2.getD w 0)) (rng N.length)

theorem axU_sound (B W J : ℕ) (L : BT) (h c0 : ℕ) (hh : axU B W J L h c0 = true) (C : Finset (ℕ × Bool))
    (hC : dec c0 ∈ C) : R B J W L C := by
  unfold axU at hh
  rw [Bool.and_eq_true, allB_eq, List.all_eq_true] at hh
  obtain ⟨e, he, hek⟩ := srch_sound J h L hh.1
  refine ⟨e, he, fun c hc => ?_⟩
  rw [hek] at hc
  have := hh.2 c hc; rw [Nat.beq_eq] at this; subst this; exact hC

theorem ax_sound (B W J : ℕ) (L : BT) (N : List (List ℕ)) (s t hs ht : ℕ) (H1 H2 : List ℕ)
    (h : axChk B W J L N s t hs ht H1 H2 = true) : ∀ D ∈ ClsG N s t, R B J W L D := by
  unfold axChk at h
  simp only [Bool.and_eq_true, allB_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro D hD
  unfold ClsG at hD
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hD
  rcases hD with ((rfl | rfl) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · exact axU_sound B W J L _ _ h1 _ (by rw [Finset.mem_singleton, dec_eq_iff]; rfl)
  · exact axU_sound B W J L _ _ h2 _ (by rw [Finset.mem_singleton, dec_eq_iff]; rfl)
  · have := (h3 w (mem_rng _ _ hw)).1
    unfold ax1 at this
    rw [Bool.and_eq_true, allB_eq, List.all_eq_true] at this
    obtain ⟨e, he, hek⟩ := srch_sound J _ L this.1
    refine ⟨e, he, fun c hc => ?_⟩
    rw [hek] at hc
    have hc2 := this.2 c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, lcont_iff] at hc2
    rcases hc2 with hc2 | ⟨hc2, hc3⟩
    · rw [Finset.mem_insert]; left; rw [dec_eq_iff]; exact hc2
    · rw [Finset.mem_insert]; right
      rw [Finset.mem_image]
      refine ⟨Nat.div c 2, List.mem_toFinset.2 hc3, ?_⟩
      rw [eq_comm, dec_eq_iff]; show c = 2 * (c / 2) + 0; have : c % 2 = 0 := hc2; omega
  · have := (h3 w (mem_rng _ _ hw)).2
    unfold ax2 at this
    rw [Bool.and_eq_true, allB_eq, List.all_eq_true] at this
    obtain ⟨e, he, hek⟩ := srch_sound J _ L this.1
    refine ⟨e, he, fun c hc => ?_⟩
    rw [hek] at hc
    have hc2 := this.2 c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, lcont_iff] at hc2
    rcases hc2 with hc2 | ⟨hc2, hc3⟩
    · rw [Finset.mem_insert]; left; rw [dec_eq_iff]; exact hc2
    · rw [Finset.mem_insert]; right
      rw [Finset.mem_image]
      refine ⟨Nat.div c 2, List.mem_toFinset.2 hc3, ?_⟩
      rw [eq_comm, dec_eq_iff]; show c = 2 * (c / 2) + 1; have : c % 2 = 1 := hc2; omega

def L0 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [32769, 131073, 196609, 753668, 819204, 1540112, 43024385, 47742977]) 1897 (.lf [62160898, 66879490, 81297410, 86016002, 100433926, 105152518, 133300229, 133365765])) 4233 (.nd (.lf [138706948, 142802949, 142868485, 209682450, 209747988, 219185170, 219250708, 219971600]) 7113 (.nd (.lf [233078801, 233144337, 233701396, 233766932, 323715138, 323780676, 324501584, 333217858]) 10171 (.lf [333283396, 334004304, 334069840, 334790720, 337608833, 337674369, 338231428, 338296964])))) 10345 (.nd (.nd (.lf [338985104, 588419072, 593137664, 607555584, 612274176, 626700288, 631418880, 645832704]) 19853 (.lf [650551296, 664969216, 669687808, 684113920, 688832512, 21409890315, 21409955851, 21419393035])) 653670 (.nd (.lf [21419458571, 22103556107, 22103621643, 22113058827, 22113124363, 22179741710, 22179807246, 22189244430]) 677164 (.nd (.lf [22189309966, 22787784715, 22787850251, 22797287435, 22797352971, 22887530505, 22887596041, 22887661578]) 698478 (.lf [22887727114, 22888218636, 22888284172, 23481450507, 23481516043, 23490953227, 23491018763, 23557636110]))))) 718924 (.nd (.nd (.nd (.lf [23557701646, 23567138830, 23567204366, 23571759113, 23571824649, 23571890186, 23571955722, 24184815626]) 738064 (.lf [24184881162, 24194318346, 24194383882, 24878481418, 24878546954, 24887984138, 24888049674, 25562710026])) 780114 (.nd (.lf [25562775562, 25572212746, 25572278282, 25662455818, 25662521354, 25662586890, 25662652426, 26256375818]) 801283 (.nd (.lf [26256441354, 26265878538, 26265944074, 26346684426, 26346749962, 26346815498, 26346881034, 26959740938]) 822748 (.lf [26959806474, 26969243662, 26969309198, 27653406730, 27653472266, 27662909454, 27662974990, 28337635346])))) 864798 (.nd (.nd (.lf [28337700882, 28347138070, 28347203606, 28437381146, 28437446682, 28437512218, 28437577756, 29031301138]) 885967 (.nd (.lf [29031366674, 29040803862, 29040869398, 29121609754, 29121675290, 29121740826, 29121806364, 30504222746]) 930917 (.lf [30504288282, 30513725458, 30513790994, 30514511896, 31882117146, 31882182682, 31891619858, 31891685394]))) 973279 (.nd (.lf [31892406296, 33910849562, 33910915098, 33916256280, 33920352282, 33920417818, 35269738534, 35269804070]) 1076798 (.nd (.lf [35284516908, 35294019628, 35369517106, 35369582642, 35370139704, 35370205240, 35877781539, 35877847075]) 1095193 (.lf [35887284259, 35887349795, 35977560105, 35977625641, 35977691178, 35977756714, 35978248236, 35983097896])))))) 1098238 (.nd (.nd (.nd (.nd (.lf [35987062825, 35987128361, 35987193898, 35987259434, 36647632934, 36647698470, 36657135654, 36657201190]) 1118848 (.lf [36662411308, 36662476844, 36671914028, 36671979564, 36747411506, 36747477042, 36748034104, 36748099640])) 1121873 (.nd (.lf [36761534497, 36761600033, 36761665570, 36761731106, 36762157092, 36762222628, 36762288168, 36762353704]) 1136953 (.nd (.lf [37255675939, 37255741475, 37265178659, 37265244195, 37355454505, 37355520041, 37355585578, 37355651114]) 1140019 (.lf [37356142636, 37360992296, 37364957225, 37365022761, 37365088298, 37365153834, 37446385700, 37447073840])))) 1203534 (.nd (.nd (.lf [39437402152, 39537082408, 40131067944, 40221311016, 42212327496, 42312007784, 42905993288, 42996236392]) 1327346 (.nd (.lf [43494473794, 43494539330, 43503976518, 43504042054, 43594219594, 43594285130, 43594350666, 43594416204]) 1351995 (.lf [44302172242, 44302237778, 44302958680, 44311674962, 44311740498, 44312461400, 44872368194, 44872433730]))) 1369686 (.nd (.lf [44881870918, 44881936454, 44972113994, 44972179530, 44972245066, 44972310604, 44981616722, 44981682258]) 1372734 (.nd (.lf [44981747794, 44981813332, 44982403160, 44987252816, 45086146626, 45086212162, 45086277698, 45086343236]) 1375944 (.lf [45086933064, 45680066642, 45680132178, 45680853080, 45680918608, 45689569362, 45689634898, 45690355800]))))) 1394361 (.nd (.nd (.nd (.lf [45690421328, 45771161672, 45771292752, 45771358288, 47038955594, 47039021130, 47048458322, 47048523858]) 1435829 (.lf [47049244760, 47152988226, 47153053762, 47153774664, 47162490946, 47162556482, 47163277384, 47163342928])) 1439333 (.nd (.lf [47164063808, 48416849994, 48416915530, 48426352722, 48426418258, 48427139160, 48530882626, 48530948162]) 1481069 (.nd (.lf [48531669064, 48540385346, 48540450882, 48541171784, 48541237328, 48541958208, 49067688074, 49067753610]) 1497592 (.lf [49073094792, 49077190794, 49077256330, 49157963938, 49158029474, 49158586536, 49158652072, 49167466658])))) 1500474 (.nd (.nd (.lf [49167532194, 49168089256, 49168154792, 49173495968, 50345672835, 50345738371, 50355175555, 50355241091]) 1539473 (.nd (.lf [50445451401, 50445516937, 50445582474, 50445648010, 50446139532, 50450989192, 50454954121, 50455019657]) 1539767 (.lf [50455085194, 50455150730, 50535727265, 50535792801, 50535858338, 50535923874, 50536349860, 50536415396]))) 1542251 (.nd (.lf [50536480936, 50536546472, 50537103536, 50545229985, 50545295521, 50545361058, 50545426594, 50545852580]) 1542539 (.nd (.lf [50545918116, 50545983656, 50546049192, 50551390368, 51215302802, 51215368338, 51215925400, 51215990936]) 1563439 (.lf [51230769328, 51240272048, 51319832706, 51319898242, 51320455304, 51320520840, 51321143456, 51321208992]))))))

def L1 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [53312028832, 53411709088, 54005694624, 54095937696, 56086954272, 56186634656, 56780620064, 56870863264]) 1796322 (.lf [58861879616, 58961559840, 59555545408, 59645788448, 60029206786, 60029272322, 60038709510, 60038775046])) 1834990 (.nd (.lf [60128952586, 60129018122, 60129083658, 60129149196, 60242985282, 60243050818, 60243116354, 60243181892]) 1838494 (.nd (.lf [60243771720, 60950937922, 60951003458, 60951724360, 60952510784, 60960440642, 60960506178, 60961227080]) 1860413 (.lf [60962013504, 61407101186, 61407166722, 61416603910, 61416669446, 61506846986, 61506912522, 61506978058])))) 1877046 (.nd (.nd (.lf [61507043596, 61516349714, 61516415250, 61516480786, 61516546324, 61517136152, 61521985808, 61620879682]) 1880522 (.nd (.lf [61620945218, 61621010754, 61621076292, 61621666120, 61630382402, 61630447938, 61630513474, 61630579012]) 1880834 (.lf [61631168840, 61631234384, 61631299920, 61631955264, 61636804928, 61734912258, 61734977794, 61735043330]))) 1884006 (.nd (.lf [61735108868, 61735698696, 61736485184, 62328832322, 62328897858, 62329618760, 62329684304, 62330405184]) 1902175 (.nd (.lf [62330470720, 62338335042, 62338400578, 62339121480, 62339187024, 62339907904, 62339973440, 62420713792]) 1904933 (.lf [62420844864, 62420910400, 63033836224, 63473680899, 63473746435, 63483183621, 63483249157, 63512052230]))))) 1938236 (.nd (.nd (.nd (.lf [63512117764, 63521554950, 63521620484, 63587713553, 63587779089, 63588336148, 63588401684, 63621333522]) 1941571 (.lf [63621399060, 63622119952, 63701746241, 63701811777, 63702368836, 63702434372, 63703122512, 63725863554])) 1944761 (.nd (.lf [63725929092, 63726650000, 63727436480, 64411730624, 64509837826, 64509903364, 64510624272, 64511410752]) 1979113 (.nd (.lf [64851575299, 64851640835, 64861078021, 64861143557, 64889946630, 64890012164, 64899449350, 64899514884]) 1982593 (.lf [64965607953, 64965673489, 64966230548, 64966296084, 64975110673, 64975176209, 64975733268, 64975798804])))) 1983619 (.nd (.nd (.lf [64999227922, 64999293460, 65000014352, 65000079888, 65079640641, 65079706177, 65080263236, 65080328772]) 1986115 (.nd (.lf [65081016912, 65089143361, 65089208897, 65089765956, 65089831492, 65090519632, 65103757954, 65103823492]) 1986833 (.lf [65104544400, 65104609936, 65105330880, 65105396416, 65193673217, 65193738753, 65194295812, 65194361348]))) 1989595 (.nd (.lf [65195049488, 65195639360, 65195704896, 65195770496, 65502511619, 65502577155, 65512014339, 65512079875]) 2002023 (.nd (.lf [65602290185, 65602355721, 65602421258, 65602486794, 65602978316, 65607827976, 65611792905, 65611858441]) 2002317 (.lf [65611923978, 65611989514, 65692566049, 65692631585, 65692697122, 65692762658, 65693188644, 65693254180])))))) 2004801 (.nd (.nd (.nd (.nd (.lf [65693319720, 65693385256, 65693942320, 65702068769, 65702134305, 65702199842, 65702265378, 65702691364]) 2005089 (.lf [65702756900, 65702822440, 65702887976, 65708229152, 65801847425, 65801912961, 65801978498, 65802044034])) 2008132 (.nd (.lf [65802470020, 65802535556, 65802601096, 65802666632, 65803223696, 65803289248, 65803354784, 65803944576]) 2028707 (.nd (.lf [66476671618, 66476737154, 66477294216, 66477359752, 66477982368, 66478047904, 66488107648, 67186655872]) 2071543 (.lf [67880321664, 69961581696, 70061262464, 70655247488, 70745491072, 72736507136, 72836187264, 73430172928])))) 2243665 (.nd (.nd (.lf [73520415872, 75511432448, 75611112704, 76205098240, 76295341312, 78286359296, 78386039040, 78980025088]) 2413033 (.nd (.lf [79070267648, 81061284352, 81160964608, 81754950144, 81845193216, 82453498368, 83137661440, 83836211712]) 2561398 (.lf [83931895808, 84529877504, 84625561600, 85214106112, 85309790208, 85907771904, 86003456000, 86592000512]))) 2643162 (.nd (.lf [86611137536, 86701249024, 86701314560, 86710751744, 86710817280, 87285666304, 87304803328, 87385477632]) 2666795 (.nd (.lf [87385543168, 87394980352, 87395045888, 87969894912, 87989031936, 88079143424, 88079208960, 88088646144]) 2688254 (.lf [88088711680, 88663560704, 88682697728, 88763372032, 88763437568, 88772874752, 88772940288, 89366926336]))))) 2727846 (.nd (.nd (.nd (.lf [89386062848, 89476174848, 89476240384, 89485677568, 89485743104, 90060592128, 90079728640, 90160403456]) 2751479 (.lf [90160468992, 90169906176, 90169971712, 90744824832, 90763961344, 90854077440, 90854142976, 90863580160])) 2772938 (.nd (.lf [90863645696, 91438490624, 91457627136, 91538306048, 91538371584, 91547808768, 91547874304, 92141855744]) 2812530 (.nd (.lf [92160994304, 92251108352, 92251173888, 92260606976, 92260672512, 92835521536, 92854660096, 92935336960]) 2836163 (.lf [92935402496, 92944835584, 92944901120, 93519750144, 93538888704, 93629002752, 93629068288, 93638501376])))) 2857622 (.nd (.nd (.lf [93638566912, 94213415936, 94232554496, 94313231360, 94313296896, 94322729984, 94322795520, 94916783104]) 2897214 (.nd (.lf [94935918592, 95026029568, 95026096128, 95035532288, 95035598848, 95610448896, 95629584384, 95710258176]) 2920847 (.lf [95710324736, 95719760896, 95719827456, 96294677504, 96313812992, 96403923968, 96403990528, 96413426688]))) 2942306 (.nd (.lf [96413493248, 96988343296, 97007478784, 97088152576, 97088219136, 97097655296, 97097721856, 97691715584]) 2981898 (.nd (.lf [97710852096, 97725110272, 97725175808, 97734612992, 97734678528, 97800972288, 97801037824, 97810475008]) 2984940 (.lf [97810540544, 98385381376, 98404517888, 98409273344, 98409338880, 98418776064, 98418841600, 98485200896]))))))

def L2 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [98485266432, 98494703616, 98494769152, 99069609984, 99088746496, 99103004672, 99103070208, 99112507392]) 3024675 (.lf [99112572928, 99178866688, 99178932224, 99188369408, 99188434944, 99763275776, 99782412288, 99787167744])) 3045264 (.nd (.lf [99787233280, 99796670464, 99796736000, 99863095296, 99863160832, 99872598016, 99872663552, 3517835935755]) 107355835 (.nd (.lf [3517836001291, 3517845438475, 3517845504011, 3519213830155, 3519213895691, 3519223332875, 3519223398411, 3519294832650]) 107400357 (.lf [3519294898186, 3618426945547, 3618427011083, 3618436448267, 3618436513803, 3618484256782, 3618484322318, 3618493759502])))) 110427668 (.nd (.nd (.lf [3618493825038, 3619804839947, 3619804905483, 3619814342667, 3619814408203, 3619862151182, 3619862216718, 3619871653902]) 110469718 (.lf [3619871719438, 3619876405258, 3619876470794, 3717630623755, 3717630689291, 3717640126475, 3717640192011, 3719008518155])) 113495135 (.nd (.lf [3719008583691, 3719018020875, 3719018086411, 3719089520650, 3719089586186, 3721156100105, 3721156165641, 3721156788236]) 113560695 (.nd (.lf [3721156853772, 3721165602825, 3721165668361, 3721166290956, 3721166356492, 3721166389256, 3818221633547, 3818221699083]) 116523167 (.lf [3818231136267, 3818231201803, 3818278944782, 3818279010318, 3818288447502, 3818288513038, 3819599527947, 3819599593483]))))) 116565217 (.nd (.nd (.nd (.lf [3819609030667, 3819609096203, 3819656839182, 3819656904718, 3819666341902, 3819666407438, 3819671093258, 3819671158794]) 116588128 (.lf [3820359778313, 3820359843849, 3820369281033, 3820369346569, 3820370067464, 3920200237066, 3920200302602, 3920209739790])) 119635309 (.nd (.lf [3920209805326, 3921578131466, 3921578197002, 3921587634190, 3921587699726, 3921659133962, 3921659199500, 4020791246858]) 122704813 (.nd (.lf [4020791312394, 4020800749582, 4020800815118, 4022169141258, 4022169206794, 4022178643982, 4022178709518, 4022240706570]) 122749047 (.lf [4022240772108, 4119994925082, 4119994990618, 4120004427806, 4120004493342, 4121372819482, 4121372885018, 4121382322206])))) 125774609 (.nd (.nd (.lf [4121382387742, 4121453821978, 4121453887516, 4123520401434, 4123520466970, 4123529904154, 4123529969690, 4123530690584]) 128802061 (.nd (.lf [4220585934874, 4220586000410, 4220595437598, 4220595503134, 4221963829274, 4221963894810, 4221973331998, 4221973397534]) 128846295 (.lf [4222035394586, 4222035460124, 4222724079642, 4222724145178, 4222733582362, 4222733647898, 4222734368792, 4423212433434]))) 134985733 (.nd (.lf [4423212498970, 4423221936154, 4423222001690, 4423222722584, 4424590327834, 4424590393370, 4424599830554, 4424599896090]) 135028095 (.nd (.lf [4424600616984, 4623007121434, 4623007186970, 4623016624154, 4623016689690, 4623017410584, 4624385015834, 4624385081370]) 141125321 (.lf [4624394518554, 4624394584090, 4624395304984, 4919924523034, 4919924588570, 4919934025754, 4919934091290, 4920632999960])))))) 150165804 (.nd (.nd (.nd (.nd (.lf [4920633065496, 4921302417434, 4921302482970, 4921311920154, 4921311985690, 5119700205614, 5119700271150, 5120427556908]) 156282901 (.lf [5121078100014, 5121078165550, 5128694530106, 5128694595642, 5128699936824, 5128704032826, 5128704098362, 5218846572587])) 159266560 (.nd (.lf [5218846638123, 5218856075307, 5218856140843, 5219616555050, 5219616620586, 5219626057770, 5219626123306, 5220224466987]) 159308610 (.nd (.lf [5220224532523, 5220233969707, 5220234035243, 5220325031976, 5220325097512, 5220994449450, 5220994514986, 5221003952170]) 159332398 (.lf [5221004017706, 5221008441385, 5221008506921, 5319494893614, 5319494959150, 5319504396334, 5319504461870, 5320222244908])))) 162360300 (.nd (.nd (.lf [5320222310444, 5320872788014, 5320872853550, 5320882290734, 5320882356270, 5328489218106, 5328489283642, 5328494624824]) 162612876 (.nd (.lf [5328498720826, 5328498786362, 5330556059690, 5330556125226, 5330561466408, 5330565562410, 5330565627946, 5418641260587]) 165363810 (.lf [5418641326123, 5418650763307, 5418650828843, 5419411243050, 5419411308586, 5419420745770, 5419420811306, 5420019154987]))) 165405860 (.nd (.lf [5420019220523, 5420028657707, 5420028723243, 5420119719976, 5420119785512, 5420789137450, 5420789202986, 5420798640170]) 165429648 (.nd (.lf [5420798705706, 5420803129385, 5420803194921, 5505429602339, 5505429667875, 5505439105059, 5505439170595, 5506807496739]) 168054430 (.lf [5506807562275, 5506816999459, 5506817064995, 5516476481579, 5516476547115, 5516476612650, 5516476678186, 5516485984299]))))) 168349794 (.nd (.nd (.nd (.lf [5516486049835, 5516486115370, 5516486180906, 5516533792814, 5516533858350, 5516543295534, 5516543361070, 5518519599147]) 168411855 (.lf [5518519664683, 5518529101867, 5518529167403, 5518538604587, 5518538670123, 5518548107307, 5518548172843, 5518619344937])) 168414899 (.nd (.lf [5518619410473, 5518619476010, 5518619541546, 5518619607082, 5518619672618, 5518620033068, 5518620098604, 5518628880425]) 168415190 (.nd (.lf [5518628945961, 5518629011498, 5518629077034, 5518629666856, 5519897493547, 5519897559083, 5519906996267, 5519907061803]) 168454483 (.lf [5519916498987, 5519916564523, 5519926001707, 5519926067243, 5519997239337, 5519997304873, 5519997370410, 5519997435946])))) 168456955 (.nd (.nd (.lf [5519997501482, 5519997567018, 5519997927468, 5519997993004, 5520700473385, 5520700538921, 5520701259816, 5528264900666]) 168709258 (.nd (.lf [5528264966202, 5528279679032, 5528289181752, 5529623789606, 5529623855142, 5529657442348, 5529666945068, 5529723568178]) 168753773 (.lf [5529723633714, 5529724190776, 5529724256312, 5530331742250, 5530331807786, 5530346520616, 5530356023336, 5531001684006]))) 168792778 (.nd (.lf [5531001749542, 5531011186726, 5531011252262, 5531035336748, 5531035402284, 5531044839468, 5531044905004, 5531101462578]) 168795823 (.nd (.lf [5531101528114, 5531102085176, 5531102150712, 5531115716642, 5531115782178, 5531116339240, 5531116404776, 5531709636650]) 168814383 (.lf [5531709702186, 5531724415016, 5531733917736, 5604642717731, 5604642783267, 5604652220451, 5604652285987, 5606020612131]))))))

def L3 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [5606020677667, 5606030114851, 5606030180387, 5613613449254, 5613613514790, 5613622951974, 5613623017510, 5614991343654]) 171355939 (.lf [5614991409190, 5615000846374, 5615000911910, 5615680159787, 5615680225323, 5615680290858, 5615680356394, 5615689662507])) 171377250 (.nd (.lf [5615689728043, 5615689793578, 5615689859114, 5619110608939, 5619110674475, 5619120111659, 5619120177195, 5619129614379]) 171482229 (.nd (.lf [5619129679915, 5619139117099, 5619139182635, 5619186794542, 5619186860078, 5619186925614, 5619186991150, 5619196297262]) 171484264 (.lf [5619196362798, 5619196428334, 5619196493870, 5619200917545, 5619200983081, 5619201048618, 5619201114154, 5619201179690])))) 171484413 (.nd (.nd (.lf [5619201245226, 5619210387497, 5619210453033, 5619210518570, 5619210584106, 5619211075628, 5619211141164, 5619211173928]) 171506152 (.nd (.lf [5619913588777, 5619913654313, 5619914276908, 5619914342444, 5619914375208, 5620488503339, 5620488568875, 5620498006059]) 171523989 (.lf [5620498071595, 5620507508779, 5620507574315, 5620517011499, 5620517077035, 5620564688942, 5620564754478, 5620564820014]))) 171526028 (.nd (.lf [5620564885550, 5620574191662, 5620574257198, 5620574322734, 5620574388270, 5620578811945, 5620578877481, 5620578943018]) 171526459 (.nd (.lf [5620579008554, 5620579074090, 5620579139626, 5628081340466, 5628081406002, 5628090843186, 5628090908722, 5628181119034]) 171758459 (.lf [5628181184570, 5628181250106, 5628181315642, 5628181807160, 5628186656824, 5628190621754, 5628190687290, 5628190752826]))))) 171758753 (.nd (.nd (.nd (.lf [5628190818362, 5630148050979, 5630148116515, 5630148182050, 5630148247586, 5630157553699, 5630157619235, 5630157684770]) 171818779 (.lf [5630157750306, 5630247829545, 5630247895081, 5630247960618, 5630248026154, 5630248091690, 5630248157226, 5630248648744])) 171821701 (.nd (.lf [5630253498408, 5630257332265, 5630257397801, 5630257463338, 5630257528874, 5630257594410, 5630257659946, 5631525945379]) 171860535 (.nd (.lf [5631526010915, 5631526076450, 5631526141986, 5631535448099, 5631535513635, 5631535579170, 5631535644706, 5631625723945]) 171863580 (.lf [5631625789481, 5631625855018, 5631625920554, 5631625986090, 5631626051626, 5631626543144, 5631631392808, 5631635226665])))) 171863870 (.nd (.nd (.lf [5631635292201, 5631635357738, 5631635423274, 5631635488810, 5631635554346, 5705224290339, 5705224355875, 5705233793059]) 174109920 (.nd (.lf [5705233858595, 5706602184739, 5706602250275, 5706611687459, 5706611752995, 5716271169579, 5716271235115, 5716271300650]) 174446758 (.lf [5716271366186, 5716280672299, 5716280737835, 5716280803370, 5716280868906, 5716328480814, 5716328546350, 5716337983534]))) 174448793 (.nd (.lf [5716338049070, 5717649063979, 5717649129515, 5717649195050, 5717649260586, 5717658566699, 5717658632235, 5717658697770]) 174489098 (.nd (.lf [5717658763306, 5717706375214, 5717706440750, 5717715877934, 5717715943470, 5717720629290, 5717720694826, 5718314287147]) 174509105 (.lf [5718314352683, 5718323789867, 5718323855403, 5718333292587, 5718333358123, 5718342795307, 5718342860843, 5718414032937])))))) 174512149 (.nd (.nd (.nd (.nd (.lf [5718414098473, 5718414164010, 5718414229546, 5718414295082, 5718414360618, 5718414721068, 5718414786604, 5719692181547]) 174551155 (.lf [5719692247083, 5719701684267, 5719701749803, 5719711186987, 5719711252523, 5719720689707, 5719720755243, 5719791927337])) 174554199 (.nd (.lf [5719791992873, 5719792058410, 5719792123946, 5719792189482, 5719792255018, 5719792615468, 5719792681004, 5719801430057]) 174554489 (.nd (.lf [5719801495593, 5719801561130, 5719801626666, 5719801692202, 5719801757738, 5719802118188, 5719802183724, 5719802216488]) 174575658 (.lf [5720495161385, 5720495226921, 5720495947816, 5728059588666, 5728059654202, 5728069091386, 5728069156922, 5728074367032])))) 174807247 (.nd (.nd (.lf [5728083869752, 5728083935288, 5729418477606, 5729418543142, 5729452130348, 5729461633068, 5729518256178, 5729518321714]) 174851040 (.nd (.lf [5729518878776, 5729518944312, 5730126430250, 5730126495786, 5730135932970, 5730135998506, 5730141208616, 5730150711336]) 174870324 (.lf [5730150776872, 5730796372006, 5730796437542, 5730805874726, 5730805940262, 5730830024748, 5730830090284, 5730839527468]))) 174891345 (.nd (.lf [5730839593004, 5730896150578, 5730896216114, 5730896773176, 5730896838712, 5730910404642, 5730910470178, 5730911027240]) 174893527 (.nd (.lf [5730911092776, 5731504324650, 5731504390186, 5731513827370, 5731513892906, 5731519103016, 5731528605736, 5731528671272]) 174950772 (.lf [5732786896931, 5732786962467, 5732796399651, 5732796465187, 5732805902371, 5732805967907, 5732806033442, 5732806098978]))))) 174951642 (.nd (.nd (.nd (.lf [5732815405091, 5732815470627, 5732815536162, 5732815601698, 5732863082534, 5732863148070, 5732863213606, 5732863279142]) 174953387 (.lf [5732872585254, 5732872650790, 5732872716326, 5732872781862, 5732886675497, 5732886741033, 5732886806570, 5732886872106])) 174953838 (.nd (.lf [5732887363628, 5732887429164, 5732896178217, 5732896243753, 5732896309290, 5732896374826, 5732896440362, 5732896505898]) 174954128 (.nd (.lf [5732896866348, 5732896931884, 5732905680937, 5732905746473, 5732905812010, 5732905877546, 5732905943082, 5732906008618]) 174954418 (.lf [5732906369068, 5732906434604, 5732911349800, 5732962861106, 5732962926642, 5732962992178, 5732963057714, 5732963549240])))) 174956165 (.nd (.nd (.lf [5732963614776, 5732963680312, 5732976984097, 5732977049633, 5732977115170, 5732977180706, 5732977246242, 5732977311778]) 174956594 (.nd (.lf [5732977672228, 5732977803304, 5732977868840, 5732977934376, 5732986486817, 5732986552353, 5732986617890, 5732986683426]) 174956871 (.lf [5732986748962, 5732986814498, 5732987174948, 5732987306024, 5732987371560, 5732987437096, 5804437405731, 5804437471267]))) 177137662 (.nd (.lf [5804446908451, 5804446973987, 5805815300131, 5805815365667, 5805824802851, 5805824868387, 5813408137254, 5813408202790]) 177411427 (.nd (.lf [5813417639974, 5813417705510, 5814786031654, 5814786097190, 5814795534374, 5814795599910, 5815474847787, 5815474913323]) 177474212 (.lf [5815474978858, 5815475044394, 5815484350507, 5815484416043, 5815484481578, 5815484547114, 5816852742187, 5816852807723]))))))

def L4 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [5816852873258, 5816852938794, 5816862244907, 5816862310443, 5816862375978, 5816862441514, 5816933744682, 5816933810218]) 177578897 (.lf [5818905296939, 5818905362475, 5818914799659, 5818914865195, 5818924302379, 5818924367915, 5818933805099, 5818933870635])) 177581222 (.nd (.lf [5818981482542, 5818981548078, 5818981613614, 5818981679150, 5818990985262, 5818991050798, 5818991116334, 5818991181870]) 177581653 (.nd (.lf [5818995605545, 5818995671081, 5818995736618, 5818995802154, 5818995867690, 5818995933226, 5819708276777, 5819708342313]) 177603423 (.lf [5819708964908, 5819709030444, 5819709063208, 5820283191339, 5820283256875, 5820292694059, 5820292759595, 5820302196779])))) 177621529 (.nd (.nd (.lf [5820302262315, 5820311699499, 5820311765035, 5820359376942, 5820359442478, 5820359508014, 5820359573550, 5820368879662]) 177623564 (.lf [5820368945198, 5820369010734, 5820369076270, 5820373499945, 5820373565481, 5820373631018, 5820373696554, 5820373762090])) 177623713 (.nd (.lf [5820373827626, 5820383002665, 5820383068201, 5820383133738, 5820383199274, 5820383264810, 5820383330346, 5820383789096]) 177852662 (.nd (.lf [5827876028466, 5827876094002, 5827885531186, 5827885596722, 5827975807034, 5827975872570, 5827975938106, 5827976003642]) 177855876 (.lf [5827981344824, 5827985309754, 5827985375290, 5827985440826, 5827985506362, 5829942738979, 5829942804515, 5829942870050]))))) 177915739 (.nd (.nd (.nd (.lf [5829942935586, 5829952241699, 5829952307235, 5829952372770, 5829952438306, 5830042517545, 5830042583081, 5830042648618]) 177918784 (.lf [5830042714154, 5830042779690, 5830042845226, 5830048186408, 5830052020265, 5830052085801, 5830052151338, 5830052216874])) 177919076 (.nd (.lf [5830052282410, 5830052347946, 5831320633379, 5831320698915, 5831320764450, 5831320829986, 5831330136099, 5831330201635]) 177958077 (.nd (.lf [5831330267170, 5831330332706, 5831420411945, 5831420477481, 5831420543018, 5831420608554, 5831420674090, 5831420739626]) 177961001 (.lf [5831426080808, 5831429914665, 5831429980201, 5831430045738, 5831430111274, 5831430176810, 5831430242346, 5831990575139])))) 177978230 (.nd (.nd (.lf [5831990640675, 5832000077859, 5832000143395, 5832009580579, 5832009646115, 5832009711650, 5832009777186, 5832019083299]) 177979100 (.nd (.lf [5832019148835, 5832019214370, 5832019279906, 5832099856425, 5832099921961, 5832099987498, 5832100053034, 5832109359145]) 177981855 (.lf [5832109424681, 5832109490218, 5832109555754, 5832109621290, 5832109686826, 5832115028008, 5832118861865, 5832118927401]))) 177982147 (.nd (.lf [5832118992938, 5832119058474, 5832119124010, 5832119189546, 5832181284900, 5832181973040, 5832190787620, 5832190853156]) 177984359 (.nd (.lf [5832191475760, 5832191574048, 5907793903650, 5907793969186, 5907803406370, 5907803471906, 5909171798054, 5909171863590]) 180333902 (.lf [5909181300774, 5909181366310, 5918840782890, 5918840848426, 5918840913962, 5918840979498, 5918850285614, 5918850351150])))))) 180628980 (.nd (.nd (.nd (.nd (.lf [5918850416686, 5918850482222, 5920883900458, 5920883965994, 5920893403178, 5920893468714, 5920902905898, 5920902971434]) 180691907 (.lf [5920912408622, 5920912474158, 5920983646250, 5920983711786, 5920983777322, 5920983842858, 5920983908394, 5920983973932])) 180694372 (.nd (.lf [5920993181738, 5920993247274, 5920993312810, 5920993378346, 5920993968168, 5922261794866, 5922261860402, 5922271297586]) 180733379 (.nd (.lf [5922271363122, 5922280800306, 5922280865842, 5922290303030, 5922290368566, 5922361540666, 5922361606202, 5922361671738]) 180736137 (.lf [5922361737274, 5922361802810, 5922361868348, 5923064774714, 5923064840250, 5923065561144, 5924328636466, 5924328702002])))) 180796452 (.nd (.nd (.lf [5924338139186, 5924338204722, 5924428382266, 5924428447802, 5924428513338, 5924428578874, 5925706530866, 5925706596402]) 180838502 (.nd (.lf [5925716033586, 5925716099122, 5925806276666, 5925806342202, 5925806407738, 5925806473274, 6007007019042, 6007007084578]) 183319596 (.lf [6007016521762, 6007016587298, 6008384913446, 6008384978982, 6008394416166, 6008394481702, 6018044461098, 6018044526634]))) 183656146 (.nd (.lf [6018044592170, 6018044657706, 6018053963822, 6018054029358, 6018054094894, 6018054160430, 6021474910250, 6021474975786]) 183761121 (.nd (.lf [6021484412970, 6021484478506, 6021493915690, 6021493981226, 6021503418414, 6021503483950, 6021565218858, 6021565284394]) 183763591 (.lf [6021565349930, 6021565415466, 6021565481002, 6021565546540, 6021574688810, 6021574754346, 6021574819882, 6021574885418]))))) 183763900 (.nd (.nd (.nd (.lf [6021575475240, 6022277890106, 6022277955642, 6022278676536, 6022852804658, 6022852870194, 6022862307378, 6022862372914]) 183803461 (.lf [6022871810098, 6022871875634, 6022881312822, 6022881378358, 6022943113274, 6022943178810, 6022943244346, 6022943309882])) 183805645 (.nd (.lf [6022943375418, 6022943440956, 6024344731706, 6024344797242, 6024345518136, 6024354234418, 6024354299954, 6024355020856]) 183890461 (.nd (.lf [6025722626106, 6025722691642, 6025723412536, 6025732128818, 6025732194354, 6025732915256, 6107588591682, 6107588657218]) 186389102 (.lf [6107598094402, 6107598159938, 6108966486086, 6108966551622, 6108975988806, 6108976054342, 6118635470922, 6118635536458])))) 186725940 (.nd (.nd (.lf [6118635601994, 6118635667530, 6118644973646, 6118645039182, 6118645104718, 6118645170254, 6120013365322, 6120013430858]) 186767990 (.nd (.lf [6120013496394, 6120013561930, 6120022868046, 6120022933582, 6120022999118, 6120023064654, 6120084930634, 6120084996172]) 186788287 (.lf [6120678588490, 6120678654026, 6120688091210, 6120688156746, 6120697593930, 6120697659466, 6120707096654, 6120707162190]))) 186791331 (.nd (.lf [6120778334282, 6120778399818, 6120778465354, 6120778530890, 6120778596426, 6120778661964, 6122056482898, 6122056548434]) 186830627 (.nd (.lf [6122065985618, 6122066051154, 6122075488338, 6122075553874, 6122084991062, 6122085056598, 6122156228698, 6122156294234]) 186833385 (.lf [6122156359770, 6122156425306, 6122156490842, 6122156556380, 6122165731418, 6122165796954, 6122165862490, 6122165928026]))))))

def L5 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [6122165993562, 6122166059100, 6122166517848, 6122859462746, 6122859528282, 6122860249176, 6124123324498, 6124123390034]) 186893702 (.lf [6124132827218, 6124132892754, 6124223070298, 6124223135834, 6124223201370, 6124223266906, 6124232573018, 6124232638554])) 186896750 (.nd (.lf [6124232704090, 6124232769626, 6124233359448, 6125501218898, 6125501284434, 6125510721618, 6125510787154, 6125600964698]) 186938508 (.nd (.lf [6125601030234, 6125601095770, 6125601161306, 6125610467418, 6125610532954, 6125610598490, 6125610664026, 6125611253848]) 187229956 (.lf [6135151198306, 6135151263842, 6135160701026, 6135160766562, 6135170203746, 6135170269282, 6135170334818, 6135170400354])))) 187230826 (.nd (.nd (.lf [6135179706470, 6135179772006, 6135179837542, 6135179903078, 6135250976874, 6135251042410, 6135251107946, 6135251173482]) 187233291 (.nd (.lf [6135260479594, 6135260545130, 6135260610666, 6135260676202, 6135260741738, 6135260807276, 6135269982322, 6135270047858]) 187233585 (.lf [6135270113394, 6135270178930, 6135270244466, 6135270310004, 6135275651192, 6135284236402, 6135284301938, 6135284367474]))) 187234022 (.nd (.lf [6135284433010, 6135293739122, 6135293804658, 6135293870194, 6135293935730, 6135351476328, 6206801707074, 6206801772610]) 189416846 (.nd (.lf [6206811209794, 6206811275330, 6208179601478, 6208179667014, 6208189104198, 6208189169734, 6217839149130, 6217839214666]) 189753396 (.lf [6217839280202, 6217839345738, 6217848651854, 6217848717390, 6217848782926, 6217848848462, 6219217043530, 6219217109066]))))) 189795446 (.nd (.nd (.nd (.lf [6219217174602, 6219217240138, 6219226546254, 6219226611790, 6219226677326, 6219226742862, 6219298046026, 6219298111564]) 189858081 (.lf [6221269598282, 6221269663818, 6221279101002, 6221279166538, 6221288603722, 6221288669258, 6221298106446, 6221298171982])) 189860837 (.nd (.lf [6221359906890, 6221359972426, 6221360037962, 6221360103498, 6221360169034, 6221360234572, 6222072578138, 6222072643674]) 189882610 (.nd (.lf [6222073364568, 6222647492690, 6222647558226, 6222656995410, 6222657060946, 6222666498130, 6222666563666, 6222676000854]) 189901003 (.lf [6222676066390, 6222737801306, 6222737866842, 6222737932378, 6222737997914, 6222738063450, 6222738128988, 6222747304026])))) 189903179 (.nd (.nd (.lf [6222747369562, 6222747435098, 6222747500634, 6222747566170, 6222747631708, 6222748090456, 6224139419738, 6224139485274]) 189945685 (.nd (.lf [6224140206168, 6224148922450, 6224148987986, 6224149708888, 6224149774424, 6225517314138, 6225517379674, 6225518100568]) 189988001 (.lf [6225526816850, 6225526882386, 6225527603288, 6225527668824, 6234354876514, 6234354942050, 6234364379234, 6234364444770]))) 190257992 (.nd (.lf [6234373881954, 6234373947490, 6234374013026, 6234374078562, 6234383384678, 6234383450214, 6234383515750, 6234383581286]) 190260747 (.nd (.lf [6234464157802, 6234464223338, 6234464288874, 6234464354410, 6234473660522, 6234473726058, 6234473791594, 6234473857130]) 190261045 (.lf [6234473922666, 6234473988204, 6234479329400, 6234483163250, 6234483228786, 6234483294322, 6234483359858, 6234483425394])))))) 190261337 (.nd (.nd (.nd (.nd (.lf [6234483490932, 6234493583480, 6234493649008, 6234503086200, 6234503151728, 6234555154536, 6317736493130, 6317736558666]) 192802307 (.lf [6317745995854, 6317746061390, 6319114387530, 6319114453066, 6319123890254, 6319123955790, 6319195390026, 6319195455564])) 192909606 (.nd (.lf [6321261969482, 6321262035018, 6321271472202, 6321271537738, 6321272258632, 6323357483090, 6323357548626, 6323357614162]) 192973562 (.nd (.lf [6323357679700, 6323358269528, 6334252220514, 6334252286050, 6334261723234, 6334261788770, 6334271225954, 6334271291490]) 193306907 (.lf [6334280728678, 6334280794214, 6334351966314, 6334352031850, 6334352097386, 6334352162922, 6334352228458, 6334352293996])))) 193330686 (.nd (.nd (.lf [6335059918954, 6335059984490, 6335060705384, 6335630114882, 6335630180418, 6335639617602, 6335639683138, 6335649120322]) 193348669 (.nd (.lf [6335649185858, 6335658623046, 6335658688582, 6335729860682, 6335729926218, 6335729991754, 6335730057290, 6335730122826]) 193351141 (.lf [6335730188364, 6335739363402, 6335739428938, 6335739494474, 6335739560010, 6335739625546, 6335739691084, 6335740149832]))) 193354611 (.nd (.lf [6335843893346, 6335843958882, 6335844024418, 6335844089954, 6335844155490, 6335844221028, 6336437813322, 6336437878858]) 193372760 (.nd (.lf [6336438599752, 6336529039464, 6423915102298, 6423915167834, 6423924605018, 6423924670554, 6423925391448, 6425292996698]) 196084383 (.lf [6425293062234, 6425302499418, 6425302564954, 6425303285848, 6434976268402, 6434976333938, 6434977054840, 6434985771122]))))) 196380183 (.nd (.nd (.nd (.lf [6434985836658, 6434986557560, 6436354162770, 6436354228306, 6436354949208, 6436355014744, 6436363665490, 6436363731026]) 196422255 (.lf [6436364451928, 6436364517464, 6436426514544, 6436426580080, 6517531181130, 6517531246666, 6517540683854, 6517540749390])) 198941317 (.nd (.lf [6518909075530, 6518909141066, 6518918578254, 6518918643790, 6518990078026, 6518990143564, 6521056657482, 6521056723018]) 199007146 (.nd (.lf [6521066160202, 6521066225738, 6521066946632, 6522434551898, 6522434617434, 6522444054618, 6522444120154, 6522444841048]) 199403287 (.lf [6534046908514, 6534046974050, 6534056411234, 6534056476770, 6534065913954, 6534065979490, 6534075416678, 6534075482214])))) 199406331 (.nd (.nd (.lf [6534146654314, 6534146719850, 6534146785386, 6534146850922, 6534146916458, 6534146981996, 6534854606954, 6534854672490]) 199427960 (.nd (.lf [6534855393384, 6534864109682, 6534864175218, 6534864896120, 6535424802882, 6535424868418, 6535434305602, 6535434371138]) 199445917 (.lf [6535443808322, 6535443873858, 6535453311046, 6535453376582, 6535524548682, 6535524614218, 6535524679754, 6535524745290]))) 199448389 (.nd (.lf [6535524810826, 6535524876364, 6535534051402, 6535534116938, 6535534182474, 6535534248010, 6535534313546, 6535534379084]) 199448695 (.nd (.lf [6535534837832, 6535638581346, 6535638646882, 6535638712418, 6535638777954, 6535638843490, 6535638909028, 6536232501322]) 199469988 (.lf [6536232566858, 6536233287752, 6536242004050, 6536242069586, 6536242790488, 6536242856024, 6536323727464, 6536323793008]))))))

def L6 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [6537591390282, 6537591455818, 6537600893002, 6537600958538, 6537601679432, 6537705422946, 6537705488482, 6537706209384]) 199515226 (.lf [6537714925634, 6537714991170, 6537715712072, 6537715777608, 6537716498528, 6623709790298, 6623709855834, 6623719293018])) 202139873 (.nd (.lf [6623719358554, 6623720079448, 6625087684698, 6625087750234, 6625097187418, 6625097252954, 6625097973848, 6634770956402]) 202477143 (.nd (.lf [6634771021938, 6634771742840, 6634780459122, 6634780524658, 6634781245560, 6636148850770, 6636148916306, 6636149637208]) 202519217 (.lf [6636149702744, 6636158353490, 6636158419026, 6636159139928, 6636159205464, 6636221202544, 6636221268080, 6636828459090])))) 202539933 (.nd (.nd (.lf [6636828524626, 6636828590162, 6636828655700, 6636919455816, 6820748689482, 6820748755018, 6820758192202, 6820758257738]) 208153045 (.lf [6820758978632, 6822126583898, 6822126649434, 6822136086618, 6822136152154, 6822136873048, 6833738940514, 6833739006050])) 208549452 (.nd (.lf [6833748443234, 6833748508770, 6833838686314, 6833838751850, 6833838817386, 6833838882922, 6834546638954, 6834546704490]) 208573835 (.nd (.lf [6834547425384, 6834556141682, 6834556207218, 6834556928120, 6835116834882, 6835116900418, 6835126337602, 6835126403138]) 208594256 (.lf [6835216580682, 6835216646218, 6835216711754, 6835216777290, 6835226083402, 6835226148938, 6835226214474, 6835226280010]))))) 208594570 (.nd (.nd (.nd (.lf [6835226869832, 6835330613346, 6835330678882, 6835330744418, 6835330809954, 6835924533322, 6835924598858, 6835925319752]) 208616151 (.lf [6835934036050, 6835934101586, 6835934822488, 6835934888024, 6836015759464, 6836015825008, 6837283422282, 6837283487818])) 208657621 (.nd (.lf [6837292925002, 6837292990538, 6837293711432, 6837397454946, 6837397520482, 6837398241384, 6837406957634, 6837407023170]) 208661125 (.nd (.lf [6837407744072, 6837407809608, 6837408530528, 6838661316682, 6838661382218, 6838670819402, 6838670884938, 6838671605832]) 208702861 (.lf [6838775349346, 6838775414882, 6838776135784, 6838784852034, 6838784917570, 6838785638472, 6838785704008, 6838786424928])))) 214249981 (.nd (.nd (.lf [7020543377482, 7020543443018, 7020552880202, 7020552945738, 7020553666632, 7021921271898, 7021921337434, 7021930774618]) 214292323 (.nd (.lf [7021930840154, 7021931561048, 7033533628514, 7033533694050, 7033543131234, 7033543196770, 7033633374314, 7033633439850]) 214649460 (.lf [7033633505386, 7033633570922, 7034341326954, 7034341392490, 7034342113384, 7034350829682, 7034350895218, 7034351616120]))) 214688462 (.nd (.lf [7034911522882, 7034911588418, 7034921025602, 7034921091138, 7035011268682, 7035011334218, 7035011399754, 7035011465290]) 214691796 (.nd (.lf [7035020771402, 7035020836938, 7035020902474, 7035020968010, 7035021557832, 7035125301346, 7035125366882, 7035125432418]) 214694992 (.lf [7035125497954, 7035719221322, 7035719286858, 7035720007752, 7035728724050, 7035728789586, 7035729510488, 7035729576024])))))) 214715895 (.nd (.nd (.nd (.nd (.lf [7035810447464, 7035810513008, 7037078110282, 7037078175818, 7037087613002, 7037087678538, 7037088399432, 7037192142946]) 214758063 (.lf [7037192208482, 7037192929384, 7037201645634, 7037201711170, 7037202432072, 7037202497608, 7037203218528, 7038456004682])) 214796633 (.nd (.lf [7038456070218, 7038465507402, 7038465572938, 7038466293832, 7038570037346, 7038570102882, 7038570823784, 7038579540034]) 214800403 (.nd (.lf [7038579605570, 7038580326472, 7038580392008, 7038581112928, 7117666091146, 7117666156682, 7117675593866, 7117675659402]) 217235552 (.lf [7118374568072, 7118374633608, 7119043985546, 7119044051082, 7119053488266, 7119053553802, 7128019304618, 7128019370154])))) 217530051 (.nd (.nd (.lf [7128024711336, 7128028807338, 7128028872874, 7129397199018, 7129397264554, 7129402605736, 7129406701738, 7129406767274]) 217613406 (.nd (.lf [7130756087978, 7130756153514, 7130770866344, 7130780369064, 7130846363810, 7130846429346, 7130846986408, 7130847051944]) 217616451 (.lf [7130855866530, 7130855932066, 7130856489128, 7130856554664, 7131364130978, 7131364196514, 7131373633698, 7131373699234]))) 217635007 (.nd (.lf [7131463909546, 7131463975082, 7131464040618, 7131464106154, 7131464597672, 7131469447336, 7131473412266, 7131473477802]) 217635301 (.nd (.lf [7131473543338, 7131473608874, 7132133982378, 7132134047914, 7132143485098, 7132143550634, 7132148760744, 7132158263464]) 217656199 (.lf [7132158329000, 7132224258210, 7132224323746, 7132224880808, 7132224946344, 7132233760930, 7132233826466, 7132234383528]))))) 217658522 (.nd (.nd (.nd (.lf [7132234449064, 7132247883938, 7132247949474, 7132248015010, 7132248080546, 7132248572072, 7132248637608, 7132248703144]) 217674012 (.lf [7132742025378, 7132742090914, 7132751528098, 7132751593634, 7132841803946, 7132841869482, 7132841935018, 7132842000554])) 217677226 (.nd (.lf [7132847341736, 7132851306666, 7132851372202, 7132851437738, 7132851503274, 7132933357728, 7132933423264, 7316690796683]) 223287685 (.nd (.lf [7316690862219, 7316700299403, 7316700364939, 7317460779146, 7317460844682, 7317470281866, 7317470347402, 7318068691083]) 223329735 (.lf [7318068756619, 7318078193803, 7318078259339, 7318169256072, 7318169321608, 7318838673546, 7318838739082, 7318848176266])))) 223353523 (.nd (.nd (.lf [7318848241802, 7318852665481, 7318852731017, 7327813992618, 7327814058154, 7327819399336, 7327823495338, 7327823560874]) 223669186 (.nd (.lf [7329191887018, 7329191952554, 7329197293736, 7329201389738, 7329201455274, 7330550775978, 7330550841514, 7330565554344]) 223711397 (.lf [7330575057064, 7330641051810, 7330641117346, 7330641674408, 7330641739944, 7330650554530, 7330650620066, 7330651177128]))) 223713722 (.nd (.lf [7330651242664, 7331158687907, 7331158753443, 7331158818978, 7331158884514, 7331168190627, 7331168256163, 7331168321698]) 223729504 (.nd (.lf [7331168387234, 7331258466473, 7331258532009, 7331258597546, 7331258663082, 7331258728618, 7331258794154, 7331259285672]) 223732426 (.lf [7331264135336, 7331267969193, 7331268034729, 7331268100266, 7331268165802, 7331268231338, 7331268296874, 7331928670378]))))))

def L7 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [7331928735914, 7331938173098, 7331938238634, 7331943448744, 7331952951464, 7331953017000, 7332018946210, 7332019011746]) 223755480 (.lf [7332019568808, 7332019634344, 7332028448930, 7332028514466, 7332029071528, 7332029137064, 7332042440865, 7332042506401])) 223756182 (.nd (.lf [7332042571938, 7332042637474, 7332042703010, 7332042768546, 7332043128996, 7332043260072, 7332043325608, 7332043391144]) 223771258 (.nd (.lf [7332536582307, 7332536647843, 7332536713378, 7332536778914, 7332546085027, 7332546150563, 7332546216098, 7332546281634]) 223774303 (.lf [7332636360873, 7332636426409, 7332636491946, 7332636557482, 7332636623018, 7332636688554, 7332642029736, 7332645863593])))) 223774595 (.nd (.nd (.lf [7332645929129, 7332645994666, 7332646060202, 7332646125738, 7332646191274, 7332728045728, 7332728111264, 7426333442202]) 226633713 (.nd (.lf [7426333507738, 7426338848920, 7426342944922, 7426343010458, 7430528893106, 7430528958642, 7430529515704, 7430529581240]) 226803796 (.lf [7431906787506, 7431906853042, 7431907410104, 7431907475640, 7432625324208, 7441490280586, 7441490346122, 7441495687304]))) 227096551 (.nd (.lf [7441499783306, 7441499848842, 7441580556450, 7441580621986, 7441581179048, 7441581244584, 7441590059170, 7441590124706]) 227099325 (.nd (.lf [7441590681768, 7441590747304, 7441596088480, 7511662985350, 7511663050886, 7511672488070, 7511672553606, 7517236330638]) 229407849 (.lf [7517236396174, 7517236461710, 7517236527246, 7517260611724, 7517963813004, 7518614225038, 7518614290574, 7518614356110]))))) 229449903 (.nd (.nd (.nd (.lf [7518614421646, 7526130876562, 7526130942098, 7526140379282, 7526140444818, 7526230655130, 7526230720666, 7526230786202]) 229682338 (.lf [7526230851738, 7526231343256, 7526236192920, 7526240157850, 7526240223386, 7526240288922, 7526240354458, 7528197587107])) 229742360 (.nd (.lf [7528197652643, 7528197718178, 7528197783714, 7528207089827, 7528207155363, 7528207220898, 7528207286434, 7528297365673]) 229745405 (.nd (.lf [7528297431209, 7528297496746, 7528297562282, 7528297627818, 7528297693354, 7528298184872, 7528303034536, 7528306868393]) 229745695 (.lf [7528306933929, 7528306999466, 7528307065002, 7528307130538, 7528307196074, 7530326327462, 7530326392998, 7530326458534])))) 229807328 (.nd (.nd (.lf [7530326524070, 7530341105836, 7530350608556, 7530360111276, 7530369613996, 7530426106034, 7530426171570, 7530426237106]) 229810373 (.nd (.lf [7530426302642, 7530426728632, 7530426794168, 7530426859704, 7530426925240, 7530440229025, 7530440294561, 7530440360098]) 229810804 (.lf [7530440425634, 7530440491170, 7530440556706, 7530440851620, 7530440917156, 7530440982696, 7530441048232, 7530441113768]))) 229810827 (.nd (.lf [7530441179304, 7530450387108, 7530451075248, 7530451173536, 7531704221862, 7531704287398, 7531704352934, 7531704418470]) 229849823 (.nd (.lf [7531719000236, 7531728502956, 7531738005676, 7531747508396, 7531804000434, 7531804065970, 7531804131506, 7531804197042]) 229852436 (.lf [7531804623032, 7531804688568, 7531804754104, 7531804819640, 7531818123425, 7531818188961, 7531818254498, 7531818320034])))))) 229852856 (.nd (.nd (.nd (.nd (.lf [7531818385570, 7531818451106, 7531818811556, 7531818877096, 7531818942632, 7531819008168, 7531819073704, 7532521980068]) 229874349 (.lf [7532522668208, 7532522766496, 7541287714946, 7541287780482, 7541297217666, 7541297283202, 7541387493514, 7541387559050])) 230144886 (.nd (.lf [7541387624586, 7541387690122, 7541388181640, 7541393031304, 7541396996234, 7541397061770, 7541397127306, 7541397192842]) 230147637 (.nd (.lf [7541477769378, 7541477834914, 7541477900450, 7541477965986, 7541478391976, 7541478457512, 7541478523048, 7541478588584]) 230147679 (.lf [7541479145632, 7541487272098, 7541487337634, 7541487403170, 7541487468706, 7541487894696, 7541487960232, 7541488025768])))) 230147952 (.nd (.nd (.lf [7541488091304, 7541493432480, 7542665478275, 7542665543811, 7542665609346, 7542665674882, 7542674980995, 7542675046531]) 230184177 (.nd (.lf [7542675112066, 7542675177602, 7542765256841, 7542765322377, 7542765387914, 7542765453450, 7542765518986, 7542765584522]) 230186953 (.lf [7542766076040, 7542770925704, 7542774759561, 7542774825097, 7542774890634, 7542774956170, 7542775021706, 7542775087242]))) 230189683 (.nd (.lf [7542855532705, 7542855598241, 7542855663778, 7542855729314, 7542855794850, 7542855860386, 7542856155300, 7542856220836]) 230189706 (.nd (.lf [7542856286376, 7542856351912, 7542856417448, 7542856482984, 7542857040032, 7542865035425, 7542865100961, 7542865166498]) 230189979 (.lf [7542865232034, 7542865297570, 7542865363106, 7542865723556, 7542865789096, 7542865854632, 7542865920168, 7542865985704]))))) 230190165 (.nd (.nd (.nd (.lf [7542871326880, 7603273826435, 7603273891971, 7603283329155, 7603283394691, 7604651720835, 7604651786371, 7604661223555]) 232075845 (.lf [7604661289091, 7616363823243, 7616363888779, 7616373325963, 7616373391499, 7616382828683, 7616382894219, 7616392331403])) 232433850 (.nd (.lf [7616392396939, 7616473104521, 7616473170057, 7616473235594, 7616473301130, 7617741717643, 7617741783179, 7617751220363]) 232475320 (.nd (.lf [7617751285899, 7617760723083, 7617760788619, 7617770225803, 7617770291339, 7618544697481, 7618544763017, 7627468013734]) 232771853 (.lf [7627468079270, 7627501666476, 7627511169196, 7627567792306, 7627567857842, 7627568414904, 7627568480440, 7630831714467])))) 232874505 (.nd (.nd (.lf [7630831780003, 7630841217187, 7630841282723, 7630850719907, 7630850785443, 7630850850978, 7630850916514, 7630860222627]) 232875375 (.nd (.lf [7630860288163, 7630860353698, 7630860419234, 7630931493033, 7630931558569, 7630931624106, 7630931689642, 7630932181164]) 232877717 (.lf [7630937030824, 7630940995753, 7630941061289, 7630941126826, 7630941192362, 7630950498473, 7630950564009, 7630950629546]))) 232878134 (.nd (.lf [7630950695082, 7630950760618, 7630950826154, 7630951317672, 7630956167336, 7630960001193, 7630960066729, 7630960132266]) 232878424 (.nd (.lf [7630960197802, 7630960263338, 7630960328874, 7631022424228, 7631023112368, 7631031271585, 7631031337121, 7631031402658]) 232880599 (.lf [7631031468194, 7631031894180, 7631031959716, 7631032025256, 7631032090792, 7631032680608, 7631734472865, 7631734538401]))))))

def L8 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [7631734603938, 7631734669474, 7631734735010, 7631734800546, 7631735160996, 7631735292072, 7631735357608, 7631735423144]) 232916553 (.lf [7632209608867, 7632209674403, 7632219111587, 7632219177123, 7632228614307, 7632228679843, 7632228745378, 7632228810914])) 232917423 (.nd (.lf [7632238117027, 7632238182563, 7632238248098, 7632238313634, 7632309387433, 7632309452969, 7632309518506, 7632309584042]) 232919619 (.nd (.lf [7632310075564, 7632314925224, 7632318890153, 7632318955689, 7632319021226, 7632319086762, 7632328392873, 7632328458409]) 232920182 (.lf [7632328523946, 7632328589482, 7632328655018, 7632328720554, 7632334061736, 7632337895593, 7632337961129, 7632338026666])))) 232920474 (.nd (.nd (.lf [7632338092202, 7632338157738, 7632338223274, 7632400318628, 7632401006768, 7641356239010, 7641356304546, 7641356861608]) 233195707 (.lf [7641356927144, 7641381142688, 7641390645408, 7642734133410, 7642734198946, 7642734756008, 7642734821544, 7642759037088])) 233238786 (.nd (.lf [7642768539808, 7643413577874, 7643413643410, 7643414200472, 7643414266008, 7643447918768, 7643457421488, 7643518107778]) 233261663 (.nd (.lf [7643518173314, 7643518730376, 7643518795912, 7643519418528, 7643519484064, 7711457673350, 7711457738886, 7711467176070]) 235335304 (.lf [7711467241606, 7712835567750, 7712835633286, 7712845070470, 7712845136006, 7717031018638, 7717031084174, 7717031149710]))))) 235505103 (.nd (.nd (.nd (.lf [7717031215246, 7717040521358, 7717040586894, 7717040652430, 7717040717966, 7717055299724, 7717055365260, 7717758501004]) 235527300 (.lf [7717758566540, 7718408913038, 7718408978574, 7718409044110, 7718409109646, 7718418415758, 7718418481294, 7718418546830])) 235547443 (.nd (.lf [7718418612366, 7725925564562, 7725925630098, 7725935067282, 7725935132818, 7726025343130, 7726025408666, 7726025474202]) 235779588 (.nd (.lf [7726025539738, 7726026031256, 7726030880920, 7726034845850, 7726034911386, 7726034976922, 7726035042458, 7727992275107]) 235839610 (.lf [7727992340643, 7727992406178, 7727992471714, 7728001777827, 7728001843363, 7728001908898, 7728001974434, 7728092053673])))) 235842655 (.nd (.nd (.lf [7728092119209, 7728092184746, 7728092250282, 7728092315818, 7728092381354, 7728092872872, 7728097722536, 7728101556393]) 235842945 (.nd (.lf [7728101621929, 7728101687466, 7728101753002, 7728101818538, 7728101884074, 7729370169507, 7729370235043, 7729370300578]) 235881664 (.lf [7729370366114, 7729379672227, 7729379737763, 7729379803298, 7729379868834, 7729469948073, 7729470013609, 7729470079146]))) 235884709 (.nd (.lf [7729470144682, 7729470210218, 7729470275754, 7729470767272, 7729475616936, 7729479450793, 7729479516329, 7729479581866]) 235884999 (.nd (.lf [7729479647402, 7729479712938, 7729479778474, 7730121015462, 7730121080998, 7730121146534, 7730121212070, 7730130518182]) 235904864 (.lf [7730130583718, 7730130649254, 7730130714790, 7730135793836, 7730135859372, 7730145296556, 7730145362092, 7730154799276])))))) 235905605 (.nd (.nd (.nd (.nd (.lf [7730154864812, 7730164301996, 7730164367532, 7730220794034, 7730220859570, 7730220925106, 7730220990642, 7730221416632]) 235907638 (.lf [7730221482168, 7730221547704, 7730221613240, 7730234917025, 7730234982561, 7730235048098, 7730235113634, 7730235179170])) 235908058 (.nd (.lf [7730235244706, 7730235539620, 7730235605156, 7730235670696, 7730235736232, 7730235801768, 7730235867304, 7731498909862]) 235946624 (.nd (.lf [7731498975398, 7731499040934, 7731499106470, 7731508412582, 7731508478118, 7731508543654, 7731508609190, 7731513688236]) 235947075 (.lf [7731513753772, 7731523190956, 7731523256492, 7731532693676, 7731532759212, 7731542196396, 7731542261932, 7731598688434])))) 235949669 (.nd (.nd (.lf [7731598753970, 7731598819506, 7731598885042, 7731599311032, 7731599376568, 7731599442104, 7731599507640, 7731612811425]) 235950100 (.nd (.lf [7731612876961, 7731612942498, 7731613008034, 7731613073570, 7731613139106, 7731613499556, 7731613565096, 7731613630632]) 235950125 (.lf [7731613696168, 7731613761704, 7731622314145, 7731622379681, 7731622445218, 7731622510754, 7731622576290, 7731622641826]))) 235950409 (.nd (.lf [7731623002276, 7731623067816, 7731623133352, 7731623198888, 7731623264424, 7732316668068, 7732316733604, 7732317356208]) 235971602 (.nd (.lf [7732317454496, 7741082402946, 7741082468482, 7741091905666, 7741091971202, 7741182181514, 7741182247050, 7741182312586]) 236242138 (.lf [7741182378122, 7741182869640, 7741187719304, 7741191684234, 7741191749770, 7741191815306, 7741191880842, 7741272457378]))))) 236244889 (.nd (.nd (.nd (.lf [7741272522914, 7741272588450, 7741272653986, 7741273079976, 7741273145512, 7741273211048, 7741273276584, 7741281960098]) 236245179 (.lf [7741282025634, 7741282091170, 7741282156706, 7741282582696, 7741282648232, 7741282713768, 7741282779304, 7741288120480])) 236281133 (.nd (.lf [7742460166275, 7742460231811, 7742460297346, 7742460362882, 7742469668995, 7742469734531, 7742469800066, 7742469865602]) 236284178 (.nd (.lf [7742559944841, 7742560010377, 7742560075914, 7742560141450, 7742560206986, 7742560272522, 7742560764040, 7742565613704]) 236284468 (.lf [7742569447561, 7742569513097, 7742569578634, 7742569644170, 7742569709706, 7742569775242, 7742650220705, 7742650286241])))) 236286937 (.nd (.nd (.lf [7742650351778, 7742650417314, 7742650482850, 7742650548386, 7742650843300, 7742650908836, 7742650974376, 7742651039912]) 236286960 (.nd (.lf [7742651105448, 7742651170984, 7742659723425, 7742659788961, 7742659854498, 7742659920034, 7742659985570, 7742660051106]) 236287244 (.lf [7742660411556, 7742660477096, 7742660542632, 7742660608168, 7742660673704, 7742666014880, 7744508002435, 7744508067971]))) 236343918 (.nd (.lf [7744517505155, 7744517570691, 7744527007875, 7744527073411, 7744527138946, 7744527204482, 7744536510595, 7744536576131]) 236344502 (.nd (.lf [7744536641666, 7744536707202, 7744607781001, 7744607846537, 7744607912074, 7744607977610, 7744608469132, 7744613318792]) 236346963 (.lf [7744617283721, 7744617349257, 7744617414794, 7744617480330, 7744626786441, 7744626851977, 7744626917514, 7744626983050]))))))

def L9 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [7744627048586, 7744627114122, 7744627605640, 7744632455304, 7744636289161, 7744636354697, 7744636420234, 7744636485770]) 236347551 (.lf [7744636551306, 7744636616842, 7744707559585, 7744707625121, 7744707690658, 7744707756194, 7744708182180, 7744708247716])) 236349741 (.nd (.lf [7744708313256, 7744708378792, 7744717062305, 7744717127841, 7744717193378, 7744717258914, 7744717324450, 7744717389986]) 236350027 (.nd (.lf [7744717684900, 7744717750436, 7744717815976, 7744717881512, 7744717947048, 7744718012584, 7744726565025, 7744726630561]) 236350302 (.lf [7744726696098, 7744726761634, 7744726827170, 7744726892706, 7744727253156, 7744727318696, 7744727384232, 7744727449768])))) 236350327 (.nd (.nd (.lf [7744727515304, 7744732856480, 7744808681616, 7744809402496, 7803068514435, 7803068579971, 7803078017155, 7803078082691]) 238172803 (.nd (.lf [7804446408835, 7804446474371, 7804455911555, 7804455977091, 7816158511243, 7816158576779, 7816168013963, 7816168079499]) 238530808 (.lf [7816177516683, 7816177582219, 7816187019403, 7816187084939, 7816267792521, 7816267858057, 7816267923594, 7816267989130]))) 238572278 (.nd (.lf [7817536405643, 7817536471179, 7817545908363, 7817545973899, 7817555411083, 7817555476619, 7817564913803, 7817564979339]) 238596783 (.nd (.lf [7818339385481, 7818339451017, 7827262701734, 7827262767270, 7827296354476, 7827305857196, 7827362480306, 7827362545842]) 238872165 (.lf [7827363102904, 7827363168440, 7828640596134, 7828640661670, 7828650098854, 7828650164390, 7828674248876, 7828674314412]))))) 238912468 (.nd (.nd (.nd (.lf [7828683751596, 7828683817132, 7828740374706, 7828740440242, 7828740997304, 7828741062840, 7828754628770, 7828754694306]) 238914650 (.lf [7828755251368, 7828755316904, 7830626402467, 7830626468003, 7830635905187, 7830635970723, 7830645407907, 7830645473443])) 238972337 (.nd (.lf [7830645538978, 7830645604514, 7830654910627, 7830654976163, 7830655041698, 7830655107234, 7830726181033, 7830726246569]) 238974802 (.nd (.lf [7830726312106, 7830726377642, 7830726869164, 7830731718824, 7830735683753, 7830735749289, 7830735814826, 7830735880362]) 238975378 (.lf [7830745186473, 7830745252009, 7830745317546, 7830745383082, 7830745448618, 7830745514154, 7830746005672, 7830750855336])))) 238975668 (.nd (.nd (.lf [7830754689193, 7830754754729, 7830754820266, 7830754885802, 7830754951338, 7830755016874, 7830817112228, 7830817800368]) 238999303 (.nd (.lf [7831529160865, 7831529226401, 7831529291938, 7831529357474, 7831529423010, 7831529488546, 7831529848996, 7831529980072]) 238999330 (.lf [7831530045608, 7831530111144, 7832004296867, 7832004362403, 7832013799587, 7832013865123, 7832023302307, 7832023367843]))) 239014387 (.nd (.lf [7832023433378, 7832023498914, 7832032805027, 7832032870563, 7832032936098, 7832033001634, 7832104075433, 7832104140969]) 239016852 (.nd (.lf [7832104206506, 7832104272042, 7832104763564, 7832109613224, 7832113578153, 7832113643689, 7832113709226, 7832113774762]) 239017428 (.lf [7832123080873, 7832123146409, 7832123211946, 7832123277482, 7832123343018, 7832123408554, 7832128749736, 7832132583593])))))) 239017720 (.nd (.nd (.nd (.nd (.lf [7832132649129, 7832132714666, 7832132780202, 7832132845738, 7832132911274, 7832195006628, 7832195694768, 7832204509348]) 239019915 (.lf [7832204574884, 7832204640424, 7832205197488, 7832205295776, 7841150927010, 7841150992546, 7841151549608, 7841151615144])) 239293226 (.nd (.lf [7841160429730, 7841160495266, 7841161052328, 7841161117864, 7841175830688, 7841185333408, 7841185398944, 7842528821410]) 239334988 (.nd (.lf [7842528886946, 7842529444008, 7842529509544, 7842538324130, 7842538389666, 7842538946728, 7842539012264, 7842553725088]) 239336036 (.lf [7842563227808, 7842563293344, 7843208265874, 7843208331410, 7843208888472, 7843208954008, 7843242606768, 7843252109488])))) 239358911 (.nd (.nd (.lf [7843312795778, 7843312861314, 7843313418376, 7843313483912, 7843314106528, 7843314172064, 7843797303430, 7843797368966]) 239373701 (.nd (.lf [7843797434502, 7843797500038, 7843812081804, 7843821584524, 7843831087244, 7843840589964, 7843897082002, 7843897147538]) 239376746 (.lf [7843897213074, 7843897278610, 7843897704600, 7843897770136, 7843897835672, 7843897901208, 7843921363108, 7843922051248]))) 239377773 (.nd (.lf [7843930865828, 7843931553968, 7843940368548, 7843941056688, 7844001611906, 7844001677442, 7844001742978, 7844001808514]) 239379951 (.nd (.lf [7844002234504, 7844002300040, 7844002365576, 7844002431112, 7844002988192, 7844003053728, 7844003119264, 7844010983553]) 239380220 (.lf [7844011049089, 7844011114626, 7844011180162, 7844011245698, 7844011311234, 7844011606148, 7844011671684, 7844011737224]))))) 239380243 (.nd (.nd (.nd (.lf [7844011802760, 7844011868296, 7844011933832, 7844012359824, 7844012490912, 7844012556448, 7844012621984, 7932805152936]) 242090292 (.lf [7932814688424, 7932815474848, 8033386725544, 8033396195496, 8033396981920, 8132500160808, 8132599841064, 8133878055240])) 248229593 (.nd (.lf [8133987303784, 8133987369320, 8134681035112, 8147072483752, 8147081986472, 8147172983200, 8233091170600, 8233181413672]) 251278508 (.nd (.lf [8233894150504, 8234469065032, 8234568876392, 8234568941928, 8246285664680, 8246295167400, 8246376661408, 8321864892690]) 253963164 (.lf [8321864958226, 8321874395410, 8321874460946, 8321964638490, 8321964704026, 8321964769562, 8321964835098, 8323242787090])))) 254005214 (.nd (.nd (.lf [8323242852626, 8323252289810, 8323252355346, 8323342532890, 8323342598426, 8323342663962, 8323342729498, 8333025804594]) 254303768 (.nd (.lf [8333025870130, 8333025935666, 8333026001202, 8333026591032, 8333035307314, 8333035372850, 8333035438386, 8333035503922]) 254304080 (.lf [8333036093752, 8334954889538, 8334954955074, 8334964392258, 8334964457794, 8334973894978, 8334973960514, 8334983397702]))) 254363509 (.nd (.lf [8334983463238, 8335054635338, 8335054700874, 8335054766410, 8335054831946, 8335054897482, 8335054963020, 8335168668002]) 254369163 (.nd (.lf [8335168733538, 8335168799074, 8335168864610, 8335168930146, 8335168995684, 8335169454440, 8335178989896, 8335179120968]) 254369500 (.lf [8335179776352, 8336332783938, 8336332849474, 8336342286658, 8336342352194, 8336351789378, 8336351854914, 8336361292102]))))))

def L10 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [8336361357638, 8336432529738, 8336432595274, 8336432660810, 8336432726346, 8336432791882, 8336432857420, 8336546562402]) 254411213 (.lf [8336546627938, 8336546693474, 8336546759010, 8336546824546, 8336546890084, 8336547348840, 8338399625538, 8338399691074])) 254468052 (.nd (.lf [8338409128258, 8338409193794, 8338499371338, 8338499436874, 8338499502410, 8338499567946, 8338613404002, 8338613469538]) 254474290 (.nd (.lf [8338613535074, 8338613600610, 8338614190440, 8339777519938, 8339777585474, 8339787022658, 8339787088194, 8339877265738]) 254512858 (.lf [8339877331274, 8339877396810, 8339877462346, 8339991298402, 8339991363938, 8339991429474, 8339991495010, 8339992084840])))) 256486306 (.nd (.nd (.lf [8404543275266, 8404543340802, 8404552777986, 8404552843522, 8405921169670, 8405921235206, 8405930672390, 8405930737926]) 256823142 (.lf [8415580717322, 8415580782858, 8415580848394, 8415580913930, 8415590220046, 8415590285582, 8415590351118, 8415590416654])) 257327162 (.nd (.lf [8432096444706, 8432096510242, 8432105947426, 8432106012962, 8432115450146, 8432115515682, 8432115581218, 8432115646754]) 257328032 (.nd (.lf [8432124952870, 8432125018406, 8432125083942, 8432125149478, 8432196190506, 8432196256042, 8432196321578, 8432196387114]) 257330214 (.lf [8432196452650, 8432196518188, 8433584374088, 8435678937426, 8435679002962, 8435679723864, 8435688440146, 8435688505682]))))) 257436805 (.nd (.nd (.nd (.lf [8435689226584, 8435751027048, 8435751289200, 8435751354736, 8435760496968, 8435761283424, 8436462911810, 8436462977346]) 257460440 (.lf [8436463698248, 8436464484704, 8437056831826, 8437056897362, 8437057618264, 8437066334546, 8437066400082, 8437067120984])) 257480749 (.nd (.lf [8437129183600, 8437129249136, 8438529753410, 8438529818946, 8438530539848, 8438531326304, 8438539256130, 8438539321666]) 257523805 (.nd (.lf [8438540042568, 8438540829024, 8439907647810, 8439907713346, 8439908434248, 8439909220704, 8439917150530, 8439917216066]) 257565855 (.lf [8439917936968, 8439918723424, 8521659580690, 8521659646226, 8521669083410, 8521669148946, 8521759326490, 8521759392026])))) 260063460 (.nd (.nd (.lf [8521759457562, 8521759523098, 8521768829210, 8521768894746, 8521768960282, 8521769025818, 8521769615640, 8521774465304]) 260102462 (.nd (.lf [8523037475090, 8523037540626, 8523046977810, 8523047043346, 8523137220890, 8523137286426, 8523137351962, 8523137417498]) 260105796 (.lf [8523146723610, 8523146789146, 8523146854682, 8523146920218, 8523147510040, 8523152359704, 8532820492594, 8532820558130]))) 260401020 (.nd (.lf [8532820623666, 8532820689202, 8532821279032, 8532829995314, 8532830060850, 8532830126386, 8532830191922, 8532830781752]) 260443066 (.nd (.lf [8534198387026, 8534198452562, 8534198518098, 8534198583634, 8534199173464, 8534199239000, 8534199304536, 8534207889746]) 260443358 (.lf [8534207955282, 8534208020818, 8534208086354, 8534208676184, 8534208741720, 8534208807256, 8534270738800, 8534270804336])))))) 260459887 (.nd (.nd (.nd (.nd (.lf [8534749577538, 8534749643074, 8534759080258, 8534759145794, 8534768582978, 8534768648514, 8534778085702, 8534778151238]) 260462931 (.lf [8534849323338, 8534849388874, 8534849454410, 8534849519946, 8534849585482, 8534849651020, 8534858826058, 8534858891594])) 260463225 (.nd (.lf [8534858957130, 8534859022666, 8534859088202, 8534859153740, 8534859612488, 8534864462152, 8534963356002, 8534963421538]) 260466415 (.nd (.lf [8534963487074, 8534963552610, 8534963618146, 8534963683684, 8534964142440, 8536127471938, 8536127537474, 8536136974658]) 260502229 (.lf [8536137040194, 8536146477378, 8536146542914, 8536155980102, 8536156045638, 8536227217738, 8536227283274, 8536227348810])))) 260504987 (.nd (.nd (.lf [8536227414346, 8536227479882, 8536227545420, 8536236720458, 8536236785994, 8536236851530, 8536236917066, 8536236982602]) 260505281 (.nd (.lf [8536237048140, 8536237506888, 8536242356552, 8536341250402, 8536341315938, 8536341381474, 8536341447010, 8536341512546]) 260508471 (.lf [8536341578084, 8536342036840, 8536350753090, 8536350818626, 8536350884162, 8536350949698, 8536351015234, 8536351080772]))) 260508775 (.nd (.lf [8536351539528, 8536351605064, 8536351670600, 8536352325984, 8537045336392, 8538194313538, 8538194379074, 8538203816258]) 260565304 (.nd (.lf [8538203881794, 8538294059338, 8538294124874, 8538294190410, 8538294255946, 8538303562058, 8538303627594, 8538303693130]) 260568352 (.lf [8538303758666, 8538304348488, 8538309198152, 8538408092002, 8538408157538, 8538408223074, 8538408288610, 8538408878440]))))) 260571826 (.nd (.nd (.nd (.lf [8538417594690, 8538417660226, 8538417725762, 8538417791298, 8538418381128, 8538418446664, 8538418512200, 8538419167584]) 260607062 (.lf [8539572207938, 8539572273474, 8539581710658, 8539581776194, 8539671953738, 8539672019274, 8539672084810, 8539672150346])) 260610396 (.nd (.lf [8539681456458, 8539681521994, 8539681587530, 8539681653066, 8539682242888, 8539687092552, 8539785986402, 8539786051938]) 260613590 (.nd (.lf [8539786117474, 8539786183010, 8539786772840, 8539795489090, 8539795554626, 8539795620162, 8539795685698, 8539796275528]) 260613902 (.lf [8539796341064, 8539796406600, 8539797061984, 8549355225362, 8549355290898, 8549355356434, 8549355421970, 8549356011800])))) 260905906 (.nd (.nd (.lf [8549364728082, 8549364793618, 8549364859154, 8549364924690, 8549365514520, 8549436784968, 8549445501250, 8549445566786]) 260908375 (.nd (.lf [8549445632322, 8549445697858, 8549445763394, 8549445828932, 8549446287688, 8549455003970, 8549455069506, 8549455135042]) 260908667 (.lf [8549455200578, 8549455266114, 8549455331652, 8549455790408, 8549469258050, 8549469323586, 8549469389122, 8549469454658]))) 260909120 (.nd (.lf [8549470044488, 8549478760770, 8549478826306, 8549478891842, 8549478957378, 8549479547208, 8549537284384, 8604337963266]) 262583558 (.nd (.lf [8604338028802, 8604347465986, 8604347531522, 8605715857670, 8605715923206, 8605725360390, 8605725425926, 8615375405322]) 262920394 (.lf [8615375470858, 8615375536394, 8615375601930, 8615384908046, 8615384973582, 8615385039118, 8615385104654, 8616753299722]))))))

def L11 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [8616753365258, 8616753430794, 8616753496330, 8616762802446, 8616762867982, 8616762933518, 8616762999054, 8616834302218]) 262964916 (.lf [8616834367756, 8618905764106, 8618905829642, 8618905895178, 8618905960716, 8631891132706, 8631891198242, 8631900635426])) 263424704 (.nd (.lf [8631900700962, 8631910138146, 8631910203682, 8631910269218, 8631910334754, 8631919640870, 8631919706406, 8631919771942]) 263425288 (.nd (.lf [8631919837478, 8631990878506, 8631990944042, 8631991009578, 8631991075114, 8631991140650, 8631991206188, 8633269027138]) 263466464 (.lf [8633269092674, 8633278529858, 8633278595394, 8633288032578, 8633288098114, 8633288163650, 8633288229186, 8633297535302])))) 263467334 (.nd (.nd (.lf [8633297600838, 8633297666374, 8633297731910, 8633368772938, 8633368838474, 8633368904010, 8633368969546, 8633369035082]) 263469516 (.nd (.lf [8633369100620, 8633378275658, 8633378341194, 8633378406730, 8633378472266, 8633378537802, 8633378603340, 8633379062088]) 263470090 (.lf [8633387909450, 8633387974986, 8633388040522, 8633388106060, 8633482805602, 8633482871138, 8633482936674, 8633483002210]))) 263472994 (.nd (.lf [8633483067746, 8633483133284, 8635455471944, 8635473625426, 8635473690962, 8635474411864, 8635474477400, 8635483128146]) 263534033 (.nd (.lf [8635483193682, 8635483914584, 8635483980120, 8635545715048, 8635545977200, 8635546042736, 8636257599810, 8636257665346]) 263557690 (.lf [8636258386248, 8636258451784, 8636259172704, 8636833366344, 8636851519826, 8636851585362, 8636852306264, 8636852371800]))))) 263576081 (.nd (.nd (.nd (.lf [8636861022546, 8636861088082, 8636861808984, 8636861874520, 8636923871600, 8636923937136, 8636933177672, 8636933243208]) 263578289 (.lf [8636933374288, 8636933439824, 8638324441410, 8638324506946, 8638325227848, 8638325293384, 8638326014304, 8638333944130])) 263621033 (.nd (.lf [8638334009666, 8638334730568, 8638334796104, 8638335517024, 8638335582528, 8639702335810, 8639702401346, 8639703122248]) 263662817 (.nd (.lf [8639703187784, 8639703908704, 8639711838530, 8639711904066, 8639712624968, 8639712690504, 8639713411424, 8639713476928]) 263929012 (.lf [8648425865474, 8648425931010, 8648435368194, 8648435433730, 8648444870914, 8648444936450, 8648445001986, 8648445067522])))) 263929882 (.nd (.nd (.lf [8648454373638, 8648454439174, 8648454504710, 8648454570246, 8648525611274, 8648525676810, 8648525742346, 8648525807882]) 263932064 (.nd (.lf [8648525873418, 8648525938956, 8648649965896, 8648659468616, 8648659730768, 8648659796304, 8648665137472, 8648669233488]) 263936441 (.lf [8648669299024, 8648679391552, 8648679457088, 8648688894272, 8648688959808, 8648740962592, 8715272749322, 8715272814858]))) 265969307 (.nd (.lf [8715282252046, 8715282317582, 8716650643722, 8716650709258, 8716660146446, 8716660211982, 8716731646218, 8716731711756]) 266076606 (.nd (.lf [8718798225674, 8718798291210, 8718807728394, 8718807793930, 8718808514824, 8720893739282, 8720893804818, 8720893870354]) 266140562 (.lf [8720893935892, 8720894525720, 8731788476706, 8731788542242, 8731797979426, 8731798044962, 8731807482146, 8731807547682])))))) 266473907 (.nd (.nd (.nd (.nd (.lf [8731816984870, 8731817050406, 8731888222506, 8731888288042, 8731888353578, 8731888419114, 8731888484650, 8731888550188]) 266497686 (.lf [8732596175146, 8732596240682, 8732596961576, 8733166371138, 8733166436674, 8733175873858, 8733175939394, 8733185376578])) 266515669 (.nd (.lf [8733185442114, 8733194879302, 8733194944838, 8733266116938, 8733266182474, 8733266248010, 8733266313546, 8733266379082]) 266518141 (.nd (.lf [8733266444620, 8733275619658, 8733275685194, 8733275750730, 8733275816266, 8733275881802, 8733275947340, 8733276406088]) 266521611 (.lf [8733380149602, 8733380215138, 8733380280674, 8733380346210, 8733380411746, 8733380477284, 8733974069578, 8733974135114])))) 266539760 (.nd (.nd (.lf [8733974856008, 8734065295720, 8735332958538, 8735333024074, 8735342461258, 8735342526794, 8735343247688, 8735367233872]) 266584686 (.nd (.lf [8735446991202, 8735447056738, 8735447777640, 8735456493890, 8735456559426, 8735457280328, 8735457345864, 8735458066784]) 266624010 (.lf [8736735560024, 8736745062744, 8736844874064, 8736844939600, 8737543291208, 8737543422288, 8737543487824, 8737544077632]))) 266977637 (.nd (.lf [8748323209474, 8748323275010, 8748332712194, 8748332777730, 8748342214914, 8748342280450, 8748351717638, 8748351783174]) 266980681 (.nd (.lf [8748422955274, 8748423020810, 8748423086346, 8748423151882, 8748423217418, 8748423282956, 8748536987938, 8748537053474]) 266984165 (.lf [8748537119010, 8748537184546, 8748537250082, 8748537315620, 8748537774376, 8749244940610, 8749245006146, 8749245727048]))))) 267005814 (.nd (.nd (.nd (.lf [8749246513504, 8749701103874, 8749701169410, 8749710606594, 8749710672130, 8749720109314, 8749720174850, 8749729612038]) 267020559 (.lf [8749729677574, 8749800849674, 8749800915210, 8749800980746, 8749801046282, 8749801111818, 8749801177356, 8749810352394])) 267023023 (.nd (.lf [8749810417930, 8749810483466, 8749810549002, 8749810614538, 8749810680076, 8749811138824, 8749815988488, 8749914882338]) 267026213 (.nd (.lf [8749914947874, 8749915013410, 8749915078946, 8749915144482, 8749915210020, 8749915668776, 8749924385090, 8749924450626]) 267026505 (.lf [8749924516162, 8749924581698, 8749924647234, 8749924712772, 8749925171528, 8749925237064, 8749925302600, 8749925957984])))) 267029691 (.nd (.nd (.lf [8750028914946, 8750028980482, 8750029046018, 8750029111554, 8750029177090, 8750029242628, 8750029701384, 8750622835010]) 267047818 (.nd (.lf [8750622900546, 8750623621448, 8750623686984, 8750624407904, 8750714847552, 8837986091338, 8837986156874, 8837995594058]) 269714223 (.lf [8837995659594, 8837996380488, 8838100124002, 8838100189538, 8838100910440, 8838109626690, 8838109692226, 8838110413128]))) 269717727 (.nd (.lf [8838110478664, 8838111199584, 8839363985738, 8839364051274, 8839373488458, 8839373553994, 8839374274888, 8839478018402]) 269759463 (.nd (.lf [8839478083938, 8839478804840, 8839487521090, 8839487586626, 8839488307528, 8839488373064, 8839489093984, 8849161290050]) 270054973 (.lf [8849161355586, 8849162076488, 8849162862944, 8849170792770, 8849170858306, 8849171579208, 8849172365664, 8850539184450]))))))

def L12 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [8850539249986, 8850539970888, 8850540036424, 8850540757344, 8850540822848, 8850548687170, 8850548752706, 8850549473608]) 270097337 (.lf [8850549539144, 8850550260064, 8850550325568, 8850612322624, 8850612388160, 8915067437322, 8915067502858, 8915076940046])) 272066559 (.nd (.lf [8915077005582, 8916445331722, 8916445397258, 8916454834446, 8916454899982, 8916526334218, 8916526399756, 8918592913674]) 272173858 (.nd (.lf [8918592979210, 8918602416394, 8918602481930, 8918603202824, 8919970808090, 8919970873626, 8919980310810, 8919980376346]) 272216220 (.lf [8919981097240, 8931583164706, 8931583230242, 8931592667426, 8931592732962, 8931602170146, 8931602235682, 8931611672870])))) 272571159 (.nd (.nd (.lf [8931611738406, 8931682910506, 8931682976042, 8931683041578, 8931683107114, 8931683172650, 8931683238188, 8932390863146]) 272594938 (.lf [8932390928682, 8932391649576, 8932400365874, 8932400431410, 8932401152312, 8932961059138, 8932961124674, 8932970561858])) 272612629 (.nd (.lf [8932970627394, 8932980064578, 8932980130114, 8932989567302, 8932989632838, 8933060804938, 8933060870474, 8933060936010]) 272615387 (.nd (.lf [8933061001546, 8933061067082, 8933061132620, 8933070307658, 8933070373194, 8933070438730, 8933070504266, 8933070569802]) 272615681 (.lf [8933070635340, 8933071094088, 8933174837602, 8933174903138, 8933174968674, 8933175034210, 8933175099746, 8933175165284]))))) 272636986 (.nd (.nd (.nd (.lf [8933768757578, 8933768823114, 8933769544008, 8933778260306, 8933778325842, 8933779046744, 8933779112280, 8933859983720]) 272639772 (.lf [8933860049264, 8935127646538, 8935127712074, 8935137149258, 8935137214794, 8935137935688, 8935241679202, 8935241744738])) 272681960 (.nd (.lf [8935242465640, 8935251181890, 8935251247426, 8935251968328, 8935252033864, 8935252754784, 8936505540938, 8936505606474]) 272720796 (.nd (.lf [8936515043658, 8936515109194, 8936515830088, 8936619573602, 8936619639138, 8936620360040, 8936629076290, 8936629141826]) 272724300 (.lf [8936629862728, 8936629928264, 8936630649184, 8948117897474, 8948117963010, 8948127400194, 8948127465730, 8948136902914])))) 273075469 (.nd (.nd (.lf [8948136968450, 8948146405638, 8948146471174, 8948217643274, 8948217708810, 8948217774346, 8948217839882, 8948217905418]) 273077941 (.nd (.lf [8948217970956, 8948331675938, 8948331741474, 8948331807010, 8948331872546, 8948331938082, 8948332003620, 8948332462376]) 273103016 (.lf [8949039628610, 8949039694146, 8949040415048, 8949041201504, 8949049131330, 8949049196866, 8949049917768, 8949050704224]))) 273116937 (.nd (.lf [8949495791874, 8949495857410, 8949505294594, 8949505360130, 8949514797314, 8949514862850, 8949524300038, 8949524365574]) 273119981 (.nd (.lf [8949595537674, 8949595603210, 8949595668746, 8949595734282, 8949595799818, 8949595865356, 8949605040394, 8949605105930]) 273120275 (.lf [8949605171466, 8949605237002, 8949605302538, 8949605368076, 8949605826824, 8949610676488, 8949709570338, 8949709635874])))))) 273123465 (.nd (.nd (.nd (.nd (.lf [8949709701410, 8949709766946, 8949709832482, 8949709898020, 8949710356776, 8949719073090, 8949719138626, 8949719204162]) 273123757 (.lf [8949719269698, 8949719335234, 8949719400772, 8949719859528, 8949719925064, 8949719990600, 8949720645984, 8949823602946])) 273126943 (.nd (.lf [8949823668482, 8949823734018, 8949823799554, 8949823865090, 8949823930628, 8949824389384, 8950417523010, 8950417588546]) 273145090 (.nd (.lf [8950418309448, 8950418374984, 8950419095904, 8950427025730, 8950427091266, 8950427812168, 8950427877704, 8950428598624]) 273145406 (.lf [8950428664128, 8950509535552, 8950509601088, 8951662379274, 8951662444810, 8951671881994, 8951671947530, 8951672668424])))) 273186536 (.nd (.nd (.lf [8951776411938, 8951776477474, 8951777198376, 8951785914690, 8951785980226, 8951786701128, 8951786766664, 8951787487584]) 273190016 (.nd (.lf [8951890444546, 8951890510082, 8951891230984, 8951892017440, 8951899947266, 8951900012802, 8951900733704, 8951900799240]) 273190354 (.lf [8951901520160, 8951901585728, 8951902306560, 9037780779338, 9037780844874, 9037790282058, 9037790347594, 9037791068488]))) 275814661 (.nd (.lf [9037894812002, 9037894877538, 9037895598440, 9037904314690, 9037904380226, 9037905101128, 9037905166664, 9037905887584]) 275853231 (.nd (.lf [9039158673738, 9039158739274, 9039168176458, 9039168241994, 9039168962888, 9039272706402, 9039272771938, 9039273492840]) 275857001 (.lf [9039282209090, 9039282274626, 9039282995528, 9039283061064, 9039283781984, 9048955978050, 9048956043586, 9048956764488]))))) 276152269 (.nd (.nd (.nd (.lf [9048957550944, 9048965480770, 9048965546306, 9048966267208, 9048967053664, 9050333872450, 9050333937986, 9050334658888]) 276194297 (.lf [9050334724424, 9050335445344, 9050335510848, 9050343375170, 9050343440706, 9050344161608, 9050344227144, 9050344948064])) 276194611 (.nd (.lf [9050345013568, 9050407010624, 9050407076160, 9051014267208, 9051014398288, 9051014463824, 9051105263936, 9212692627978]) 281149069 (.nd (.lf [9212692693514, 9212702130702, 9212702196238, 9213443572234, 9213443637772, 9214070522378, 9214070587914, 9214080025102]) 281191409 (.lf [9214080090638, 9218185069067, 9218185134603, 9218194571787, 9218194637323, 9218242314766, 9218242380302, 9218251817486])))) 281318722 (.nd (.nd (.lf [9218251883022, 9219562963475, 9219563029011, 9219572466195, 9219572531731, 9219620209174, 9219620274710, 9219629711894]) 281360772 (.nd (.lf [9219629777430, 9219676996121, 9219677061657, 9219677618716, 9219677684252, 9220332814874, 9220332880410, 9220338221592]) 281382517 (.lf [9220342317594, 9220342383130, 9225193554458, 9225193619994, 9225203057170, 9225203122706, 9225203843608, 9225782624802]))) 281548544 (.nd (.lf [9225782690338, 9225792127526, 9225792193062, 9225839870506, 9225839936044, 9225849373226, 9225849438764, 9225896657458]) 281552024 (.nd (.lf [9225896722994, 9225897280056, 9225897345592, 9227160519202, 9227160584738, 9227170021926, 9227170087462, 9227217764906]) 281592341 (.lf [9227217830444, 9227227267626, 9227227333164, 9227274551858, 9227274617394, 9227275174456, 9227275239992, 9228001739298]))))))

def L13 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [9228001804836, 9228002525744, 9234719801923, 9234719867459, 9234729304643, 9234729370179, 9234777047622, 9234777113158]) 281823320 (.lf [9234786550342, 9234786615878, 9234833834569, 9234833900105, 9234834457164, 9234834522700, 9234886328914, 9234886394450])) 281826389 (.nd (.lf [9234887115352, 9236097696323, 9236097761859, 9236107199043, 9236107264579, 9236154942022, 9236155007558, 9236164444742]) 281865372 (.nd (.lf [9236164510278, 9236211728969, 9236211794505, 9236212351564, 9236212417100, 9236221231697, 9236221297233, 9236221854292]) 281867124 (.lf [9236221919828, 9236264223314, 9236264288850, 9236265009752, 9236265075280, 9236325761601, 9236325827137, 9236326384196])))) 281870314 (.nd (.nd (.lf [9236326449732, 9236327137872, 9236867547722, 9236867613258, 9236872954440, 9236877050442, 9236877115978, 9236957823586]) 281889584 (.nd (.lf [9236957889122, 9236958446184, 9236958511720, 9236967326306, 9236967391842, 9236967948904, 9236968014440, 9236973355616]) 281993115 (.lf [9240350392970, 9240350458506, 9240359895698, 9240359961234, 9240360682136, 9240464425666, 9240464491202, 9240465212104]))) 281996885 (.nd (.lf [9240473928386, 9240473993922, 9240474714824, 9240474780368, 9240475501248, 9241628410498, 9241628476034, 9241637913222]) 282032409 (.nd (.lf [9241637978758, 9241685656202, 9241685721740, 9241695158922, 9241695224460, 9241742443154, 9241742508690, 9241743065752]) 282035618 (.lf [9241743131288, 9241785434786, 9241785500324, 9241786221232, 9241794937506, 9241795003044, 9241795723952, 9241856475842]))))) 282039079 (.nd (.nd (.nd (.lf [9241856541378, 9241857098440, 9241857163976, 9241857786592, 9241857852128, 9251254534915, 9251254600451, 9251264037635]) 282326175 (.lf [9251264103171, 9251311780614, 9251311846150, 9251321283334, 9251321348870, 9251368567561, 9251368633097, 9251369190156])) 282329384 (.nd (.lf [9251369255692, 9251421061906, 9251421127442, 9251421848344, 9251482600257, 9251482665793, 9251483222852, 9251483288388]) 282332885 (.nd (.lf [9251483976528, 9251525591938, 9251525657474, 9251526378376, 9251527164864, 9252632429315, 9252632494851, 9252641932035]) 282368225 (.lf [9252641997571, 9252689675014, 9252689740550, 9252699177734, 9252699243270, 9252746461961, 9252746527497, 9252747084556])))) 282371434 (.nd (.nd (.lf [9252747150092, 9252755964689, 9252756030225, 9252756587284, 9252756652820, 9252798956306, 9252799021842, 9252799742744]) 282373041 (.nd (.lf [9252799808272, 9252860494657, 9252860560193, 9252861117252, 9252861182788, 9252861870928, 9252869997377, 9252870062913]) 282375202 (.lf [9252870619972, 9252870685508, 9252871373648, 9252903486338, 9252903551874, 9252904272776, 9252904338320, 9252905059264]))) 282376255 (.nd (.lf [9252905124800, 9252974527233, 9252974592769, 9252975149828, 9252975215364, 9252975903504, 9252976624512, 9354026680842]) 285462242 (.nd (.lf [9354026746378, 9354036183570, 9354036249106, 9354036970008, 9354140713538, 9354140779074, 9354141499976, 9354150216258]) 285466012 (.lf [9354150281794, 9354151002696, 9354151068240, 9354151789120, 9354254746370, 9354254811906, 9354255532808, 9354256319296])))))) 285469490 (.nd (.nd (.nd (.nd (.lf [9354264249090, 9354264314626, 9354265035528, 9354265101072, 9354265822016, 9354265887552, 9354266608384, 9412487315978]) 287246319 (.lf [9412487381514, 9412496818702, 9412496884238, 9413238260234, 9413238325772, 9413865210378, 9413865275914, 9413874713102])) 287288659 (.nd (.lf [9413874778638, 9417979757067, 9417979822603, 9417989259787, 9417989325323, 9418037002766, 9418037068302, 9418046505486]) 287415972 (.nd (.lf [9418046571022, 9419357651475, 9419357717011, 9419367154195, 9419367219731, 9419414897174, 9419414962710, 9419424399894]) 287458022 (.lf [9419424465430, 9419471684121, 9419471749657, 9419472306716, 9419472372252, 9420127502874, 9420127568410, 9420132909592])))) 287479767 (.nd (.nd (.lf [9420137005594, 9420137071130, 9421505397274, 9421505462810, 9421510803992, 9421514899994, 9421514965530, 9424988242458]) 287627817 (.nd (.lf [9424988307994, 9424997745170, 9424997810706, 9424998531608, 9425577312802, 9425577378338, 9425586815526, 9425586881062]) 287647539 (.lf [9425634558506, 9425634624044, 9425644061226, 9425644126764, 9425691345458, 9425691410994, 9425691968056, 9425692033592]))) 287649562 (.nd (.lf [9425700848178, 9425700913714, 9425701470776, 9425701536312, 9426955207202, 9426955272738, 9426964709926, 9426964775462]) 287689589 (.nd (.lf [9427012452906, 9427012518444, 9427021955626, 9427022021164, 9427069239858, 9427069305394, 9427069862456, 9427069927992]) 287691612 (.lf [9427078742578, 9427078808114, 9427079365176, 9427079430712, 9427796427298, 9427796492836, 9427797213744, 9427797279280]))))) 287918533 (.nd (.nd (.nd (.lf [9434514489923, 9434514555459, 9434523992643, 9434524058179, 9434571735622, 9434571801158, 9434581238342, 9434581303878]) 287922013 (.lf [9434628522569, 9434628588105, 9434629145164, 9434629210700, 9434681016914, 9434681082450, 9434681803352, 9435892384323])) 287960585 (.nd (.lf [9435892449859, 9435901887043, 9435901952579, 9435949630022, 9435949695558, 9435959132742, 9435959198278, 9436006416969]) 287964065 (.nd (.lf [9436006482505, 9436007039564, 9436007105100, 9436015919697, 9436015985233, 9436016542292, 9436016607828, 9436058911314]) 287965667 (.lf [9436058976850, 9436059697752, 9436059763280, 9436120449601, 9436120515137, 9436121072196, 9436121137732, 9436121825872])))) 287984077 (.nd (.nd (.lf [9436662235722, 9436662301258, 9436667642440, 9436671738442, 9436671803978, 9436752511586, 9436752577122, 9436753134184]) 287986853 (.nd (.lf [9436753199720, 9436762014306, 9436762079842, 9436762636904, 9436762702440, 9436768043616, 9438040130122, 9438040195658]) 288026292 (.lf [9438045536840, 9438049632842, 9438049698378, 9438130405986, 9438130471522, 9438131028584, 9438131094120, 9438139908706]))) 288029174 (.nd (.lf [9438139974242, 9438140531304, 9438140596840, 9438145938016, 9440145080970, 9440145146506, 9440154583698, 9440154649234]) 288090679 (.nd (.lf [9440155370136, 9440259113666, 9440259179202, 9440259900104, 9440268616386, 9440268681922, 9440269402824, 9440269468368]) 288094183 (.lf [9440270189248, 9441423098498, 9441423164034, 9441432601222, 9441432666758, 9441480344202, 9441480409740, 9441489846922]))))))

def L14 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [9441489912460, 9441537131154, 9441537196690, 9441537753752, 9441537819288, 9441546633874, 9441546699410, 9441547256472]) 288133158 (.lf [9441547322008, 9441580122786, 9441580188324, 9441580909232, 9441580974768, 9441589625506, 9441589691044, 9441590411952])) 288134475 (.nd (.lf [9441590477488, 9441651163842, 9441651229378, 9441651786440, 9441651851976, 9441652474592, 9441652540128, 9441660666562]) 288136619 (.nd (.lf [9441660732098, 9441661289160, 9441661354696, 9441661977312, 9441662042848, 9451049222915, 9451049288451, 9451058725635]) 288423425 (.lf [9451058791171, 9451106468614, 9451106534150, 9451115971334, 9451116036870, 9451163255561, 9451163321097, 9451163878156])))) 288426634 (.nd (.nd (.lf [9451163943692, 9451215749906, 9451215815442, 9451216536344, 9451277288257, 9451277353793, 9451277910852, 9451277976388]) 288430135 (.lf [9451278664528, 9451320279938, 9451320345474, 9451321066376, 9451321852864, 9452427117315, 9452427182851, 9452436620035])) 288465475 (.nd (.lf [9452436685571, 9452484363014, 9452484428550, 9452493865734, 9452493931270, 9452541149961, 9452541215497, 9452541772556]) 288468684 (.nd (.lf [9452541838092, 9452550652689, 9452550718225, 9452551275284, 9452551340820, 9452593644306, 9452593709842, 9452594430744]) 288470291 (.lf [9452594496272, 9452655182657, 9452655248193, 9452655805252, 9452655870788, 9452656558928, 9452664685377, 9452664750913]))))) 288472452 (.nd (.nd (.nd (.lf [9452665307972, 9452665373508, 9452666061648, 9452698174338, 9452698239874, 9452698960776, 9452699026320, 9452699747264]) 288473505 (.lf [9452699812800, 9452769215233, 9452769280769, 9452769837828, 9452769903364, 9452770591504, 9452771312512, 9453196968458])) 288488679 (.nd (.lf [9453197033994, 9453202375176, 9453206471178, 9453206536714, 9453287244322, 9453287309858, 9453287866920, 9453287932456]) 288491722 (.nd (.lf [9453296747042, 9453296812578, 9453297369640, 9453297435176, 9453302776352, 9453396525698, 9453396591234, 9453397148296]) 288494788 (.lf [9453397213832, 9453397836448, 9453397901984, 9453469565760, 9514432365067, 9514432430603, 9514441867787, 9514441933323])))) 290380931 (.nd (.nd (.lf [9515202347530, 9515202413066, 9515211850250, 9515211915786, 9515810259467, 9515810325003, 9515819762187, 9515819827723]) 290402552 (.nd (.lf [9515910824456, 9515910889992, 9516580241930, 9516580307466, 9516589744650, 9516589810186, 9516594233865, 9516594299401]) 290696886 (.lf [9525555561002, 9525555626538, 9525560967720, 9525565063722, 9525565129258, 9526933455402, 9526933520938, 9526938862120]))) 290739226 (.nd (.lf [9526942958122, 9526943023658, 9528292344362, 9528292409898, 9528307122728, 9528316625448, 9528382620194, 9528382685730]) 290783180 (.nd (.lf [9528383242792, 9528383308328, 9528392122914, 9528392188450, 9528392745512, 9528392811048, 9528900256291, 9528900321827]) 290798962 (.lf [9528900387362, 9528900452898, 9528909759011, 9528909824547, 9528909890082, 9528909955618, 9529000034857, 9529000100393])))))) 290802007 (.nd (.nd (.nd (.nd (.lf [9529000165930, 9529000231466, 9529000297002, 9529000362538, 9529000854056, 9529005703720, 9529009537577, 9529009603113]) 290802297 (.lf [9529009668650, 9529009734186, 9529009799722, 9529009865258, 9529670238762, 9529670304298, 9529679741482, 9529679807018])) 290822907 (.nd (.lf [9529685017128, 9529694519848, 9529694585384, 9529760514594, 9529760580130, 9529761137192, 9529761202728, 9529770017314]) 290825503 (.nd (.lf [9529770082850, 9529770639912, 9529770705448, 9529784009249, 9529784074785, 9529784140322, 9529784205858, 9529784271394]) 290825938 (.lf [9529784336930, 9529784697380, 9529784828456, 9529784893992, 9529784959528, 9530278150691, 9530278216227, 9530278281762])))) 290841014 (.nd (.nd (.lf [9530278347298, 9530287653411, 9530287718947, 9530287784482, 9530287850018, 9530377929257, 9530377994793, 9530378060330]) 290844059 (.nd (.lf [9530378125866, 9530378191402, 9530378256938, 9530383598120, 9530387431977, 9530387497513, 9530387563050, 9530387628586]) 290844351 (.lf [9530387694122, 9530387759658, 9530469614112, 9530469679648, 9541401346698, 9541401412234, 9541406753416, 9541410849418]))) 291180753 (.nd (.lf [9541410914954, 9541491622562, 9541491688098, 9541492245160, 9541492310696, 9541501125282, 9541501190818, 9541501747880]) 291183527 (.nd (.lf [9541501813416, 9541507154592, 9541990253187, 9541990318723, 9541990384258, 9541990449794, 9541999755907, 9541999821443]) 291198727 (.lf [9541999886978, 9541999952514, 9542090031753, 9542090097289, 9542090162826, 9542090228362, 9542090293898, 9542090359434]))))) 291201503 (.nd (.nd (.nd (.lf [9542090850952, 9542095700616, 9542099534473, 9542099600009, 9542099665546, 9542099731082, 9542099796618, 9542099862154]) 291204233 (.lf [9542180307617, 9542180373153, 9542180438690, 9542180504226, 9542180569762, 9542180635298, 9542180930212, 9542180995748])) 291204256 (.nd (.lf [9542181061288, 9542181126824, 9542181192360, 9542181257896, 9542181814944, 9542189810337, 9542189875873, 9542189941410]) 291204529 (.nd (.lf [9542190006946, 9542190072482, 9542190138018, 9542190498468, 9542190564008, 9542190629544, 9542190695080, 9542190760616]) 291204715 (.lf [9542196101792, 9542850511522, 9542850577058, 9542851134120, 9542851199656, 9542875415200, 9542884917920, 9542959792770])))) 291228023 (.nd (.nd (.lf [9542959858306, 9542960415368, 9542960480904, 9542961103520, 9542961169056, 9543368147587, 9543368213123, 9543368278658]) 291240489 (.nd (.lf [9543368344194, 9543377650307, 9543377715843, 9543377781378, 9543377846914, 9543467926153, 9543467991689, 9543468057226]) 291243534 (.lf [9543468122762, 9543468188298, 9543468253834, 9543468745352, 9543473595016, 9543477428873, 9543477494409, 9543477559946]))) 291243824 (.nd (.lf [9543477625482, 9543477691018, 9543477756554, 9543558202017, 9543558267553, 9543558333090, 9543558398626, 9543558464162]) 291246293 (.nd (.lf [9543558529698, 9543558824612, 9543558890148, 9543558955688, 9543559021224, 9543559086760, 9543559152296, 9543567704737]) 291246575 (.lf [9543567770273, 9543567835810, 9543567901346, 9543567966882, 9543568032418, 9543568392868, 9543568458408, 9543568523944]))))))

def L15 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [9543568589480, 9543568655016, 9543573996192, 9543660143232, 9544228405922, 9544228471458, 9544229028520, 9544229094056]) 291267026 (.lf [9544237908642, 9544237974178, 9544238531240, 9544238596776, 9544253309600, 9544262812320, 9544262877856, 9544337687170])) 291270073 (.nd (.lf [9544337752706, 9544338309768, 9544338375304, 9544338997920, 9544339063456, 9544342176385, 9544342241921, 9544342307458]) 291270214 (.nd (.lf [9544342372994, 9544342438530, 9544342504066, 9544342798980, 9544342864516, 9544342930056, 9544342995592, 9544343061128]) 291270237 (.lf [9544343126664, 9544343552656, 9544343683744, 9544343749280, 9544343814816, 9553295770304, 9554673664704, 9639231849098])))) 294166013 (.nd (.nd (.lf [9639231914634, 9639237255816, 9639241351818, 9639241417354, 9639322124962, 9639322190498, 9639322747560, 9639322813096]) 294169056 (.nd (.lf [9639331627682, 9639331693218, 9639332250280, 9639332315816, 9639337656992, 9642842882690, 9642842948226, 9642843505288]) 294276232 (.lf [9642843570824, 9642844193440, 9642844258976, 9643557388928, 9644220777090, 9644220842626, 9644221399688, 9644221465224]))) 294318301 (.nd (.lf [9644222087840, 9644222153376, 9653618835970, 9653618901506, 9653628338694, 9653628404230, 9653676081674, 9653676147212]) 294607104 (.nd (.lf [9653685584394, 9653685649932, 9653732868626, 9653732934162, 9653733491224, 9653733556760, 9653775860258, 9653775925796]) 294609883 (.lf [9653776646704, 9653785362978, 9653785428516, 9653786149424, 9653846901314, 9653846966850, 9653847523912, 9653847589448]))))) 294612067 (.nd (.nd (.nd (.lf [9653848212064, 9653848277600, 9653875638914, 9653875704452, 9653876425360, 9653877211840, 9654996730370, 9654996795906]) 294647407 (.lf [9655006233094, 9655006298630, 9655053976074, 9655054041612, 9655063478794, 9655063544332, 9655110763026, 9655110828562])) 294650616 (.nd (.lf [9655111385624, 9655111451160, 9655120265746, 9655120331282, 9655120888344, 9655120953880, 9655153754658, 9655153820196]) 294651933 (.nd (.lf [9655154541104, 9655154606640, 9655163257378, 9655163322916, 9655164043824, 9655164109360, 9655224795714, 9655224861250]) 294654096 (.lf [9655225418312, 9655225483848, 9655226106464, 9655226172000, 9655234298434, 9655234363970, 9655234921032, 9655234986568])))) 294654407 (.nd (.nd (.lf [9655235609184, 9655235674720, 9655253533314, 9655253598852, 9655254319760, 9655254385296, 9655255106240, 9655255171776]) 294657557 (.nd (.lf [9655338828290, 9655338893826, 9655339450888, 9655339516424, 9655340139040, 9655340204576, 9655340827264, 9701118050819]) 296054630 (.lf [9701118116355, 9701127553539, 9701127619075, 9702495945219, 9702496010755, 9702505447939, 9702505513475, 9714208047627]))) 296454105 (.nd (.lf [9714208113163, 9714217550347, 9714217615883, 9714227053067, 9714227118603, 9714236555787, 9714236621323, 9714317328905]) 296457440 (.nd (.lf [9714317394441, 9714317459978, 9714317525514, 9715585942027, 9715586007563, 9715595444747, 9715595510283, 9715604947467]) 296496735 (.lf [9715605013003, 9715614450187, 9715614515723, 9716388921865, 9716388987401, 9728675938851, 9728676004387, 9728685441571])))))) 296895920 (.nd (.nd (.nd (.nd (.lf [9728685507107, 9728694944291, 9728695009827, 9728695075362, 9728695140898, 9728704447011, 9728704512547, 9728704578082]) 296896504 (.lf [9728704643618, 9728775717417, 9728775782953, 9728775848490, 9728775914026, 9728776405548, 9728781255208, 9728785220137])) 296898965 (.nd (.lf [9728785285673, 9728785351210, 9728785416746, 9728794722857, 9728794788393, 9728794853930, 9728794919466, 9728794985002]) 296899263 (.nd (.lf [9728795050538, 9728795542056, 9728800391720, 9728804225577, 9728804291113, 9728804356650, 9728804422186, 9728804487722]) 296899553 (.lf [9728804553258, 9728875495969, 9728875561505, 9728875627042, 9728875692578, 9728876118564, 9728876184100, 9728876249640])))) 296901743 (.nd (.nd (.lf [9728876315176, 9729578697249, 9729578762785, 9729578828322, 9729578893858, 9729578959394, 9729579024930, 9729579385380]) 296923203 (.nd (.lf [9729579516456, 9729579581992, 9729579647528, 9730053833251, 9730053898787, 9730063335971, 9730063401507, 9730072838691]) 296938260 (.lf [9730072904227, 9730072969762, 9730073035298, 9730082341411, 9730082406947, 9730082472482, 9730082538018, 9730153611817]))) 296940725 (.nd (.lf [9730153677353, 9730153742890, 9730153808426, 9730154299948, 9730159149608, 9730163114537, 9730163180073, 9730163245610]) 296941019 (.nd (.lf [9730163311146, 9730172617257, 9730172682793, 9730172748330, 9730172813866, 9730172879402, 9730172944938, 9730178286120]) 296941593 (.lf [9730182119977, 9730182185513, 9730182251050, 9730182316586, 9730182382122, 9730182447658, 9741257802386, 9741257867922]))))) 297279615 (.nd (.nd (.nd (.lf [9741258424984, 9741258490520, 9741292143280, 9741301646000, 9741362332290, 9741362397826, 9741362954888, 9741363020424]) 297282826 (.lf [9741363643040, 9741363708576, 9741765935747, 9741766001283, 9741775438467, 9741775504003, 9741784941187, 9741785006723])) 297295687 (.nd (.lf [9741785072258, 9741785137794, 9741794443907, 9741794509443, 9741794574978, 9741794640514, 9741865714313, 9741865779849]) 297298152 (.nd (.lf [9741865845386, 9741865910922, 9741866402444, 9741871252104, 9741875217033, 9741875282569, 9741875348106, 9741875413642]) 297298728 (.lf [9741884719753, 9741884785289, 9741884850826, 9741884916362, 9741884981898, 9741885047434, 9741885538952, 9741890388616])))) 297299018 (.nd (.nd (.lf [9741894222473, 9741894288009, 9741894353546, 9741894419082, 9741894484618, 9741894550154, 9741955990177, 9741956055713]) 297300907 (.nd (.lf [9741956121250, 9741956186786, 9741956612772, 9741956678308, 9741956743848, 9741956809384, 9741957366448, 9741965492897]) 297301195 (.lf [9741965558433, 9741965623970, 9741965689506, 9741966115492, 9741966181028, 9741966246568, 9741966312104, 9741971653280]))) 297301483 (.nd (.lf [9741974995617, 9741975061153, 9741975126690, 9741975192226, 9741975257762, 9741975323298, 9741975618212, 9741975683748]) 297301506 (.nd (.lf [9741975749288, 9741975814824, 9741975880360, 9741975945896, 9741976502944, 9741984498337, 9741984563873, 9741984629410]) 297301779 (.lf [9741984694946, 9741984760482, 9741984826018, 9741985186468, 9741985252008, 9741985317544, 9741985383080, 9741985448616]))))))

def L16 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [9741990789792, 9743143830147, 9743143895683, 9743153332867, 9743153398403, 9743162835587, 9743162901123, 9743162966658]) 297337739 (.lf [9743163032194, 9743172338307, 9743172403843, 9743172469378, 9743172534914, 9743243608713, 9743243674249, 9743243739786])) 297340204 (.nd (.lf [9743243805322, 9743244296844, 9743249146504, 9743253111433, 9743253176969, 9743253242506, 9743253308042, 9743262614153]) 297340780 (.nd (.lf [9743262679689, 9743262745226, 9743262810762, 9743262876298, 9743262941834, 9743263433352, 9743268283016, 9743272116873]) 297341070 (.lf [9743272182409, 9743272247946, 9743272313482, 9743272379018, 9743272444554, 9743333884577, 9743333950113, 9743334015650])))) 297342959 (.nd (.nd (.lf [9743334081186, 9743334507172, 9743334572708, 9743334638248, 9743334703784, 9743335260848, 9743343387297, 9743343452833]) 297343247 (.lf [9743343518370, 9743343583906, 9743344009892, 9743344075428, 9743344140968, 9743344206504, 9743349547680, 9743352890017])) 297343535 (.nd (.lf [9743352955553, 9743353021090, 9743353086626, 9743353152162, 9743353217698, 9743353512612, 9743353578148, 9743353643688]) 297343558 (.nd (.lf [9743353709224, 9743353774760, 9743353840296, 9743362392737, 9743362458273, 9743362523810, 9743362589346, 9743362654882]) 297343833 (.lf [9743362720418, 9743363080868, 9743363146408, 9743363211944, 9743363277480, 9743363343016, 9743368684192, 9743444509328]))))) 297346331 (.nd (.nd (.nd (.lf [9743444574880, 9743445230208, 9744136864385, 9744136929921, 9744136995458, 9744137060994, 9744137126530, 9744137192066]) 297367477 (.lf [9744137486980, 9744137552516, 9744137618056, 9744137683592, 9744137749128, 9744137814664, 9744138240656, 9744138371744])) 297367506 (.nd (.lf [9744138437280, 9744138502816, 9755844477570, 9755844543106, 9755845100168, 9755845165704, 9755845788320, 9755845853856]) 297725239 (.nd (.lf [9755860632192, 9756519170690, 9756519236226, 9756519793288, 9756519858824, 9756520481440, 9756520546976, 9756539978368]) 297746261 (.lf [9756549481088, 9823769788946, 9823769854482, 9823779291666, 9823779357202, 9823869567514, 9823869633050, 9823869698586])))) 299800713 (.nd (.nd (.lf [9823869764122, 9823870255640, 9823875105304, 9823879070234, 9823879135770, 9823879201306, 9823879266842, 9828065018418]) 299928744 (.nd (.lf [9828065083954, 9828065149490, 9828065215026, 9828065641016, 9828065706552, 9828065772088, 9828065837624, 9828089987632]) 299970792 (.lf [9829442912818, 9829442978354, 9829443043890, 9829443109426, 9829443535416, 9829443600952, 9829443666488, 9829443732024]))) 299992724 (.nd (.lf [9830161580592, 9838926627458, 9838926692994, 9838936130178, 9838936195714, 9839026406026, 9839026471562, 9839026537098]) 300263263 (.nd (.lf [9839026602634, 9839027094152, 9839031943816, 9839035908746, 9839035974282, 9839036039818, 9839036105354, 9839116681890]) 300266014 (.lf [9839116747426, 9839116812962, 9839116878498, 9839117304488, 9839117370024, 9839117435560, 9839117501096, 9839118058144])))))) 300266302 (.nd (.nd (.nd (.nd (.lf [9839126184610, 9839126250146, 9839126315682, 9839126381218, 9839126807208, 9839126872744, 9839126938280, 9839127003816]) 300266490 (.lf [9839132344992, 9840304390787, 9840304456323, 9840304521858, 9840304587394, 9840313893507, 9840313959043, 9840314024578])) 300302554 (.nd (.lf [9840314090114, 9840404169353, 9840404234889, 9840404300426, 9840404365962, 9840404431498, 9840404497034, 9840404988552]) 300305476 (.nd (.lf [9840409838216, 9840413672073, 9840413737609, 9840413803146, 9840413868682, 9840413934218, 9840413999754, 9840494445217]) 300308060 (.lf [9840494510753, 9840494576290, 9840494641826, 9840494707362, 9840494772898, 9840495067812, 9840495133348, 9840495198888])))) 300308083 (.nd (.nd (.lf [9840495264424, 9840495329960, 9840495395496, 9840495952544, 9840503947937, 9840504013473, 9840504079010, 9840504144546]) 300308356 (.nd (.lf [9840504210082, 9840504275618, 9840504636068, 9840504701608, 9840504767144, 9840504832680, 9840504898216, 9840510239392]) 300370267 (.lf [9842532909714, 9842532975250, 9842533040786, 9842533106322, 9842533532312, 9842533597848, 9842533663384, 9842533728920]))) 300370739 (.nd (.lf [9842548376240, 9842557878960, 9842567381680, 9842576884400, 9842637439618, 9842637505154, 9842637570690, 9842637636226]) 300373476 (.nd (.lf [9842638062216, 9842638127752, 9842638193288, 9842638258824, 9842638750368, 9842638815904, 9842638881440, 9842638946976]) 300395244 (.lf [9843351356048, 9843352076928, 9843910804114, 9843910869650, 9843910935186, 9843911000722, 9843911426712, 9843911492248]))))) 300412340 (.nd (.nd (.nd (.lf [9843911557784, 9843911623320, 9843926270640, 9843935773360, 9843945276080, 9843954778800, 9844015334018, 9844015399554]) 300415511 (.lf [9844015465090, 9844015530626, 9844015956616, 9844016022152, 9844016087688, 9844016153224, 9844016644768, 9844016710304])) 300415551 (.nd (.lf [9844016775840, 9844016841376, 9844024705665, 9844024771201, 9844024836738, 9844024902274, 9844024967810, 9844025033346]) 300415812 (.nd (.lf [9844025328260, 9844025393796, 9844025459336, 9844025524872, 9844025590408, 9844025655944, 9844026081936, 9844026147488]) 300415839 (.lf [9844026213024, 9844026278560, 9844026344096, 9855461229059, 9855461294595, 9855461360130, 9855461425666, 9855470731779])))) 300765100 (.nd (.nd (.lf [9855470797315, 9855470862850, 9855470928386, 9855561007625, 9855561073161, 9855561138698, 9855561204234, 9855561269770]) 300767863 (.nd (.lf [9855561335306, 9855561826824, 9855566676488, 9855570510345, 9855570575881, 9855570641418, 9855570706954, 9855570772490]) 300768153 (.lf [9855570838026, 9855651283489, 9855651349025, 9855651414562, 9855651480098, 9855651545634, 9855651611170, 9855651906084]))) 300770629 (.nd (.lf [9855651971620, 9855652037160, 9855652102696, 9855652168232, 9855652233768, 9855652790816, 9855660786209, 9855660851745]) 300770902 (.nd (.lf [9855660917282, 9855660982818, 9855661048354, 9855661113890, 9855661474340, 9855661539880, 9855661605416, 9855661670952]) 300770927 (.lf [9855661736488, 9855667077664, 9855751062145, 9855751127681, 9855751193218, 9855751258754, 9855751324290, 9855751389826]))))))

def L17 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [9855751684740, 9855751750276, 9855751815816, 9855751881352, 9855751946888, 9855752012424, 9855752438416, 9855752503968]) 300773699 (.lf [9855752569504, 9855752635040, 9855752700576, 9855753159296, 9855758041728, 9855760564865, 9855760630401, 9855760695938])) 300773949 (.nd (.lf [9855760761474, 9855760827010, 9855760892546, 9855761187460, 9855761252996, 9855761318536, 9855761384072, 9855761449608]) 300773972 (.nd (.lf [9855761515144, 9855761941136, 9855762006688, 9855762072224, 9855762137760, 9855762203296, 9944626660000, 9944636195488]) 303486236 (.lf [9944636981888, 9957813060096, 10045208232608, 10045217702560, 10045218488960, 10057016738304, 10144321668256, 10144421348512])))) 309622179 (.nd (.nd (.lf [10145699562784, 10145808811424, 10145808876960, 10146502542752, 10158893991584, 10158903494304, 10158994491008, 10244912678048]) 312652677 (.nd (.lf [10245002921120, 10245715658144, 10246290572576, 10246390384032, 10246390449568, 10258107172512, 10258116675232, 10258198169216]) 315765105 (.lf [10346990962080, 10347000497440, 10347001283968, 10358784493184, 10360062542976, 10360162354816, 10360162420352, 10360177362432]))) 318834611 (.nd (.lf [10447572534688, 10447582004512, 10447582791040, 10457997674112, 10459266221184, 10459375470208, 10459375535744, 10459381040640]) 321859313 (.nd (.lf [10546685969696, 10546785650080, 10548063864096, 10548173112608, 10548173178144, 10548866843936, 10561258292512, 10561267795232]) 322307092 (.lf [10561358791808, 10647276979488, 10647367222688, 10648079959328, 10648654873888, 10648754685216, 10648754750752, 10660471473440]))))) 325332061 (.nd (.nd (.nd (.lf [10660480976160, 10660562470016, 10735935882306, 10735935947842, 10735945385026, 10735945450562, 10736035628106, 10736035693642]) 327637810 (.lf [10736035759178, 10736035824714, 10736149660770, 10736149726306, 10736149791842, 10736149857378, 10736150447208, 10737313776706])) 327676814 (.nd (.lf [10737313842242, 10737323279426, 10737323344962, 10737413522506, 10737413588042, 10737413653578, 10737413719114, 10737527555170]) 327683338 (.nd (.lf [10737527620706, 10737527686242, 10737527751778, 10737528341608, 10747210827074, 10747210892610, 10747210958146, 10747211023682]) 327978870 (.lf [10747211613512, 10747212399968, 10747220329794, 10747220395330, 10747220460866, 10747220526402, 10747221116232, 10747221902688])))) 328034237 (.nd (.nd (.lf [10749025879298, 10749025944834, 10749035382018, 10749035447554, 10749044884738, 10749044950274, 10749054387462, 10749054452998]) 328037281 (.nd (.lf [10749125625098, 10749125690634, 10749125756170, 10749125821706, 10749125887242, 10749125952780, 10749239657762, 10749239723298]) 328040765 (.lf [10749239788834, 10749239854370, 10749239919906, 10749239985444, 10749240444200, 10749353690370, 10749353755906, 10749353821442]))) 328044247 (.nd (.lf [10749353886978, 10749353952514, 10749354018052, 10749354476808, 10749355263264, 10749364798752, 10749364929856, 10749365585152]) 328076287 (.nd (.lf [10750403773698, 10750403839234, 10750413276418, 10750413341954, 10750422779138, 10750422844674, 10750432281862, 10750432347398]) 328079331 (.lf [10750503519498, 10750503585034, 10750503650570, 10750503716106, 10750503781642, 10750503847180, 10750617552162, 10750617617698])))))) 328082815 (.nd (.nd (.nd (.nd (.lf [10750617683234, 10750617748770, 10750617814306, 10750617879844, 10750618338600, 10750731584770, 10750731650306, 10750731715842]) 328086297 (.lf [10750731781378, 10750731846914, 10750731912452, 10750732371208, 10750733157664, 10761148793984, 10762426844288, 10762526655616])) 328446250 (.nd (.lf [10762526721152, 10762541663232, 10802079532034, 10802079597570, 10802089034754, 10802089100290, 10803457426438, 10803457491974]) 329695646 (.nd (.lf [10803466929158, 10803466994694, 10813116974090, 10813117039626, 10813117105162, 10813117170698, 10813126476814, 10813126542350]) 329990436 (.lf [10813126607886, 10813126673422, 10829632701474, 10829632767010, 10829642204194, 10829642269730, 10829651706914, 10829651772450])))) 330494746 (.nd (.nd (.lf [10829651837986, 10829651903522, 10829661209638, 10829661275174, 10829661340710, 10829661406246, 10829732447274, 10829732512810]) 330497210 (.nd (.lf [10829732578346, 10829732643882, 10829732709418, 10829732774956, 10846167434498, 10846167500034, 10846176937218, 10846177002754]) 330999342 (.lf [10846186439938, 10846186505474, 10846186571010, 10846186636546, 10846195942662, 10846196008198, 10846196073734, 10846196139270]))) 331001806 (.nd (.lf [10846267180298, 10846267245834, 10846267311370, 10846267376906, 10846267442442, 10846267507980, 10846381212962, 10846381278498]) 331005290 (.nd (.lf [10846381344034, 10846381409570, 10846381475106, 10846381540644, 10846381999400, 10847770183008, 10849863959874, 10849864025410]) 331111595 (.lf [10849864746312, 10849865532768, 10849873462594, 10849873528130, 10849874249032, 10849875035488, 10849936835872, 10849937098048]))))) 331113805 (.nd (.nd (.nd (.lf [10849937163584, 10849946305824, 10849947092224, 10850647934210, 10850647999746, 10850648720648, 10850649507104, 10850650293504]) 331153621 (.lf [10851241854274, 10851241919810, 10851242640712, 10851243427168, 10851251356994, 10851251422530, 10851252143432, 10851252929888])) 331155853 (.nd (.lf [10851314992448, 10851315057984, 10860361974912, 10861630522496, 10861739771008, 10861739836544, 10861745341440, 10935730570306]) 333732014 (.nd (.lf [10935730635842, 10935740073026, 10935740138562, 10935830316106, 10935830381642, 10935830447178, 10935830512714, 10935839818826]) 333735348 (.lf [10935839884362, 10935839949898, 10935840015434, 10935840605256, 10935845454920, 10935944348770, 10935944414306, 10935944479842])))) 333738542 (.nd (.nd (.lf [10935944545378, 10935945135208, 10935953851458, 10935953916994, 10935953982530, 10935954048066, 10935954637896, 10935954703432]) 333738854 (.nd (.lf [10935954768968, 10935955424352, 10935960273984, 10937108464706, 10937108530242, 10937117967426, 10937118032962, 10937208210506]) 333777108 (.lf [10937208276042, 10937208341578, 10937208407114, 10937217713226, 10937217778762, 10937217844298, 10937217909834, 10937218499656]))) 333777568 (.nd (.lf [10937223349320, 10937322243170, 10937322308706, 10937322374242, 10937322439778, 10937323029608, 10937331745858, 10937331811394]) 333780880 (.nd (.lf [10937331876930, 10937331942466, 10937332532296, 10937332597832, 10937332663368, 10937333318752, 10937338168384, 10947005515074]) 334076098 (.lf [10947005580610, 10947005646146, 10947005711682, 10947006301512, 10947007087968, 10947015017794, 10947015083330, 10947015148866]))))))

def L18 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [10947015214402, 10947015804232, 10947016590688, 10948383409474, 10948383475010, 10948383540546, 10948383606082, 10948384195912]) 334118172 (.lf [10948384261448, 10948384326984, 10948384982368, 10948385047872, 10948385113408, 10948392912194, 10948392977730, 10948393043266])) 334118442 (.nd (.lf [10948393108802, 10948393698632, 10948393764168, 10948393829704, 10948394485088, 10948394550592, 10948394616128, 10948456547648]) 334120380 (.nd (.lf [10948456613184, 10948820567298, 10948820632834, 10948830070018, 10948830135554, 10948839572738, 10948839638274, 10948849075462]) 334132359 (.lf [10948849140998, 10948920313098, 10948920378634, 10948920444170, 10948920509706, 10948920575242, 10948920640780, 10948929815818])))) 334134823 (.nd (.nd (.lf [10948929881354, 10948929946890, 10948930012426, 10948930077962, 10948930143500, 10948930602248, 10948935451912, 10949034345762]) 334138013 (.lf [10949034411298, 10949034476834, 10949034542370, 10949034607906, 10949034673444, 10949035132200, 10949043848514, 10949043914050])) 334138305 (.nd (.lf [10949043979586, 10949044045122, 10949044110658, 10949044176196, 10949044634952, 10949044700488, 10949044766024, 10949045421408]) 334138497 (.nd (.lf [10949050271040, 10949148378370, 10949148443906, 10949148509442, 10949148574978, 10949148640514, 10949148706052, 10949149164808]) 334141539 (.lf [10949149951264, 10950198461698, 10950198527234, 10950207964418, 10950208029954, 10950217467138, 10950217532674, 10950226969862]))))) 334174409 (.nd (.nd (.nd (.lf [10950227035398, 10950298207498, 10950298273034, 10950298338570, 10950298404106, 10950298469642, 10950298535180, 10950307710218]) 334176873 (.lf [10950307775754, 10950307841290, 10950307906826, 10950307972362, 10950308037900, 10950308496648, 10950313346312, 10950412240162])) 334180063 (.nd (.lf [10950412305698, 10950412371234, 10950412436770, 10950412502306, 10950412567844, 10950413026600, 10950421742914, 10950421808450]) 334180355 (.nd (.lf [10950421873986, 10950421939522, 10950422005058, 10950422070596, 10950422529352, 10950422594888, 10950422660424, 10950423315808]) 334180547 (.lf [10950428165440, 10950526272770, 10950526338306, 10950526403842, 10950526469378, 10950526534914, 10950526600452, 10950527059208])))) 334183589 (.nd (.nd (.lf [10950527845664, 10950535775490, 10950535841026, 10950535906562, 10950535972098, 10950536037634, 10950536103172, 10950536561928]) 334183857 (.nd (.lf [10950536627464, 10950536693000, 10950537348384, 10950537413952, 10950537479488, 10950538134784, 10951231145280, 10963540247618]) 334580698 (.lf [10963540313154, 10963540378690, 10963540444226, 10963541034056, 10963541820512, 10963549750338, 10963549815874, 10963549881410]))) 334580992 (.nd (.lf [10963549946946, 10963550536776, 10963551323232, 10963622593824, 10963630523650, 10963630589186, 10963630654722, 10963630720258]) 334583459 (.nd (.lf [10963630785794, 10963630851332, 10963631310088, 10963632096544, 10963640026370, 10963640091906, 10963640157442, 10963640222978]) 334583749 (.lf [10963640288514, 10963640354052, 10963640812808, 10963641599264, 10963723093248, 11001874220034, 11001874285570, 11001883722754])))))) 335750848 (.nd (.nd (.nd (.nd (.lf [11001883788290, 11003252114438, 11003252179974, 11003261617158, 11003261682694, 11012911662090, 11012911727626, 11012911793162]) 336087398 (.lf [11012911858698, 11012921164814, 11012921230350, 11012921295886, 11012921361422, 11014289556490, 11014289622026, 11014289687562])) 336129448 (.nd (.lf [11014289753098, 11014299059214, 11014299124750, 11014299190286, 11014299255822, 11014370558986, 11014370624524, 11016442020874]) 336195132 (.nd (.lf [11016442086410, 11016442151946, 11016442217484, 11029427389474, 11029427455010, 11029436892194, 11029436957730, 11029446394914]) 336591994 (.lf [11029446460450, 11029446525986, 11029446591522, 11029455897638, 11029455963174, 11029456028710, 11029456094246, 11029527135274])))) 336594458 (.nd (.nd (.lf [11029527200810, 11029527266346, 11029527331882, 11029527397418, 11029527462956, 11030805283906, 11030805349442, 11030814786626]) 336633754 (.nd (.lf [11030814852162, 11030824289346, 11030824354882, 11030824420418, 11030824485954, 11030833792070, 11030833857606, 11030833923142]) 336634338 (.lf [11030833988678, 11030905029706, 11030905095242, 11030905160778, 11030905226314, 11030905291850, 11030905357388, 11030914532426]))) 336636798 (.nd (.lf [11030914597962, 11030914663498, 11030914729034, 11030914794570, 11030914860108, 11030915318856, 11030924166218, 11030924231754]) 336637094 (.nd (.lf [11030924297290, 11030924362828, 11031019062370, 11031019127906, 11031019193442, 11031019258978, 11031019324514, 11031019390052]) 336703210 (.lf [11033090786370, 11033090851906, 11033090917442, 11033090982980, 11033091572808, 11045962122498, 11045962188034, 11045971625218]))))) 337096304 (.nd (.nd (.nd (.lf [11045971690754, 11045981127938, 11045981193474, 11045981259010, 11045981324546, 11045990630662, 11045990696198, 11045990761734]) 337096888 (.lf [11045990827270, 11046061868298, 11046061933834, 11046061999370, 11046062064906, 11046062130442, 11046062195980, 11046175900962])) 337102538 (.nd (.lf [11046175966498, 11046176032034, 11046176097570, 11046176163106, 11046176228644, 11046176687400, 11047340016898, 11047340082434]) 337138352 (.nd (.lf [11047349519618, 11047349585154, 11047359022338, 11047359087874, 11047359153410, 11047359218946, 11047368525062, 11047368590598]) 337138936 (.lf [11047368656134, 11047368721670, 11047439762698, 11047439828234, 11047439893770, 11047439959306, 11047440024842, 11047440090380])))) 337141396 (.nd (.nd (.lf [11047449265418, 11047449330954, 11047449396490, 11047449462026, 11047449527562, 11047449593100, 11047450051848, 11047454901512]) 337141690 (.nd (.lf [11047458899210, 11047458964746, 11047459030282, 11047459095820, 11047553795362, 11047553860898, 11047553926434, 11047553991970]) 337144594 (.lf [11047554057506, 11047554123044, 11047554581800, 11047563298114, 11047563363650, 11047563429186, 11047563494722, 11047563560258]))) 337144886 (.nd (.lf [11047563625796, 11047564084552, 11047564150088, 11047564215624, 11047564871008, 11047572931906, 11047572997442, 11047573062978]) 337145176 (.nd (.lf [11047573128516, 11047573718344, 11047667827970, 11047667893506, 11047667959042, 11047668024578, 11047668090114, 11047668155652]) 337148090 (.lf [11047668614408, 11049641280832, 11049658647874, 11049658713410, 11049659434312, 11049659499848, 11049660220768, 11049660286272]))))))

def L19 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11049668150594, 11049668216130, 11049668937032, 11049669002568, 11049669723488, 11049669788992, 11049731523872, 11049731786048]) 337211055 (.lf [11049731851584, 11050442622210, 11050442687746, 11050443408648, 11050443474184, 11050444195104, 11050444260672, 11050444981504])) 337250341 (.nd (.lf [11051019175232, 11051036542274, 11051036607810, 11051037328712, 11051037394248, 11051038115168, 11051038180672, 11051046044994]) 337251163 (.nd (.lf [11051046110530, 11051046831432, 11051046896968, 11051047617888, 11051047683392, 11051109680448, 11051109745984, 11051118986560]) 337253389 (.lf [11051119052096, 11051119183168, 11051119248704, 11062496855042, 11062496920578, 11062506357762, 11062506423298, 11062515860482])))) 337601194 (.nd (.nd (.lf [11062515926018, 11062515991554, 11062516057090, 11062525363206, 11062525428742, 11062525494278, 11062525559814, 11062596600842]) 337603658 (.nd (.lf [11062596666378, 11062596731914, 11062596797450, 11062596862986, 11062596928524, 11062710633506, 11062710699042, 11062710764578]) 337607142 (.lf [11062710830114, 11062710895650, 11062710961188, 11062711419944, 11062835774752, 11062845277472, 11062845539648, 11062845605184]))) 337611418 (.nd (.lf [11062850946304, 11062855042368, 11062855107904, 11062926771456, 11101771466755, 11101771532291, 11101780969475, 11101781035011]) 338841228 (.nd (.lf [11103149361159, 11103149426695, 11103158863879, 11103158929415, 11107297560582, 11107297626118, 11107307063302, 11107307128838]) 339009871 (.lf [11108675454982, 11108675520518, 11108684957702, 11108685023238, 11116234606603, 11116234672139, 11116244109323, 11116244174859]))))) 339241138 (.nd (.nd (.nd (.lf [11116253612043, 11116253677579, 11116263114765, 11116263180301, 11116291852302, 11116291917838, 11116291983374, 11116292048908]) 339242595 (.lf [11116301355022, 11116301420558, 11116301486094, 11116301551628, 11123143346194, 11123143411730, 11123152848918, 11123152914454])) 339454440 (.nd (.lf [11123243091994, 11123243157530, 11123243223066, 11123243288604, 11132769339459, 11132769404995, 11132778842179, 11132778907715]) 339745738 (.nd (.lf [11132788344899, 11132788410435, 11132797847621, 11132797913157, 11132826585158, 11132826650694, 11132826716230, 11132826781764]) 339747195 (.lf [11132836087878, 11132836153414, 11132836218950, 11132836284484, 11132883372105, 11132883437641, 11132883994700, 11132884060236])))) 339750240 (.nd (.nd (.lf [11132935866450, 11132935931986, 11132935997522, 11132936063060, 11132936652888, 11138300184706, 11138300250242, 11138309687430]) 339914238 (.nd (.lf [11138309752966, 11138399930506, 11138399996042, 11138400061578, 11138400127116, 11138513963202, 11138514028738, 11138514094274]) 339920476 (.lf [11138514159812, 11138514749640, 11149304072451, 11149304137987, 11149313575171, 11149313640707, 11149323077891, 11149323143427]))) 340250628 (.nd (.lf [11149332580613, 11149332646149, 11149361318150, 11149361383686, 11149361449222, 11149361514756, 11149370820870, 11149370886406]) 340251799 (.nd (.lf [11149370951942, 11149371017476, 11149418105097, 11149418170633, 11149418727692, 11149418793228, 11149470599442, 11149470664978]) 340254844 (.lf [11149470730514, 11149470796052, 11149471385880, 11149532137793, 11149532203329, 11149532760388, 11149532825924, 11149533514064])))))) 340258030 (.nd (.nd (.nd (.nd (.lf [11149575129474, 11149575195010, 11149575260546, 11149575326084, 11149575915912, 11149576702400, 11151390181890, 11151390247426]) 340313711 (.lf [11151399684614, 11151399750150, 11151489927690, 11151489993226, 11151490058762, 11151490124300, 11151603960386, 11151604025922])) 340319949 (.nd (.lf [11151604091458, 11151604156996, 11151604746824, 11151717993218, 11151718058754, 11151718124290, 11151718189828, 11151718779656]) 340323473 (.nd (.lf [11151719566144, 11151729101632, 11151729232704, 11151729298240, 11151729888000, 11152768076290, 11152768141826, 11152777579014]) 340355763 (.lf [11152777644550, 11152867822090, 11152867887626, 11152867953162, 11152868018700, 11152981854786, 11152981920322, 11152981985858])))) 340362001 (.nd (.nd (.lf [11152982051396, 11152982641224, 11153095887618, 11153095953154, 11153096018690, 11153096084228, 11153096674056, 11153097460544]) 340683383 (.nd (.lf [11163513097472, 11164791147776, 11164890959104, 11164891024640, 11164905966592, 11237750868162, 11237750933698, 11237751654600]) 342948988 (.lf [11237752441024, 11248780577216, 11251957205507, 11251957271043, 11251966708227, 11251966773763, 11252014451206, 11252014516742]))) 343384520 (.nd (.lf [11252023953926, 11252024019462, 11252071238153, 11252071303689, 11252071860748, 11252071926284, 11252123732498, 11252123798034]) 343387589 (.nd (.lf [11252124518936, 11252185270849, 11252185336385, 11252185893444, 11252185958980, 11252186647120, 11252209257026, 11252209322562]) 343390199 (.lf [11252210043464, 11252210829888, 11252218759746, 11252218825282, 11252219546184, 11252220332608, 11252228262530, 11252228328066]))))) 343390779 (.nd (.nd (.nd (.lf [11252229048968, 11252229835456, 11252299303681, 11252299369217, 11252299926276, 11252299991812, 11252300679952, 11252301138752]) 343392983 (.lf [11252301269824, 11252301335360, 11252301400960, 11252309035778, 11252309101314, 11252309166850, 11252309232388, 11252309822216])) 343393268 (.nd (.lf [11252310608704, 11252311395072, 11253012236802, 11253012302338, 11253013023240, 11253013809728, 11253014596352, 11253335099907]) 343424535 (.nd (.lf [11253335165443, 11253344602627, 11253344668163, 11253392345606, 11253392411142, 11253401848326, 11253401913862, 11253449132553]) 343428015 (.lf [11253449198089, 11253449755148, 11253449820684, 11253501626898, 11253501692434, 11253502413336, 11253563165249, 11253563230785])))) 343431512 (.nd (.nd (.lf [11253563787844, 11253563853380, 11253564541520, 11253587151426, 11253587216962, 11253587937864, 11253588724288, 11253596654146]) 343432517 (.nd (.lf [11253596719682, 11253597440584, 11253598227008, 11253606156930, 11253606222466, 11253606943368, 11253607729856, 11253677198081]) 343434975 (.lf [11253677263617, 11253677820676, 11253677886212, 11253678574352, 11253679164224, 11253679229760, 11253679295360, 11262726278400]))) 343749842 (.nd (.lf [11263994825984, 11264104074496, 11264104140032, 11264109644800, 11301566154755, 11301566220291, 11301575657475, 11301575723011]) 344938478 (.nd (.lf [11302944049159, 11302944114695, 11302953551879, 11302953617415, 11307092248582, 11307092314118, 11307101751302, 11307101816838]) 345107121 (.lf [11308470142982, 11308470208518, 11308479645702, 11308479711238, 11316029294603, 11316029360139, 11316038797323, 11316038862859]))))))

def L20 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11316048300043, 11316048365579, 11316057802765, 11316057868301, 11316086540302, 11316086605838, 11316086671374, 11316086736908]) 345339845 (.lf [11316096043022, 11316096108558, 11316096174094, 11316096239628, 11317407189011, 11317407254547, 11317416691731, 11317416757267])) 345380438 (.nd (.lf [11317426194451, 11317426259987, 11317435697173, 11317435762709, 11317464434710, 11317464500246, 11317464565782, 11317464631316]) 345381895 (.nd (.lf [11317473937430, 11317474002966, 11317474068502, 11317474134036, 11317521221657, 11317521287193, 11317521844252, 11317521909788]) 345404798 (.lf [11318224422929, 11318224488465, 11318225045524, 11318225111060, 11322938034194, 11322938099730, 11322947536918, 11322947602454])))) 345551690 (.nd (.nd (.lf [11323037779994, 11323037845530, 11323037911066, 11323037976604, 11323047282706, 11323047348242, 11323047413778, 11323047479316]) 345552004 (.lf [11323048069144, 11323052918800, 11332564027459, 11332564092995, 11332573530179, 11332573595715, 11332583032899, 11332583098435])) 345843278 (.nd (.lf [11332592535621, 11332592601157, 11332621273158, 11332621338694, 11332621404230, 11332621469764, 11332630775878, 11332630841414]) 345844449 (.nd (.lf [11332630906950, 11332630972484, 11332678060105, 11332678125641, 11332678682700, 11332678748236, 11332730554450, 11332730619986]) 345847494 (.lf [11332730685522, 11332730751060, 11332731340888, 11333941921859, 11333941987395, 11333951424579, 11333951490115, 11333960927299]))))) 345885040 (.nd (.nd (.nd (.lf [11333960992835, 11333970430021, 11333970495557, 11333999167558, 11333999233094, 11333999298630, 11333999364164, 11334008670278]) 345886497 (.lf [11334008735814, 11334008801350, 11334008866884, 11334055954505, 11334056020041, 11334056577100, 11334056642636, 11334065457233])) 345888230 (.nd (.lf [11334065522769, 11334066079828, 11334066145364, 11334074959953, 11334075025489, 11334075582548, 11334075648084, 11334108448850]) 345889542 (.nd (.lf [11334108514386, 11334108579922, 11334108645460, 11334109235288, 11334109300816, 11334109366352, 11334169987137, 11334170052673]) 345891437 (.lf [11334170609732, 11334170675268, 11334171363408, 11334873188417, 11334873253953, 11334873811012, 11334873876548, 11334874564688])))) 346011196 (.nd (.nd (.lf [11338094872706, 11338094938242, 11338104375430, 11338104440966, 11338194618506, 11338194684042, 11338194749578, 11338194815116]) 346014530 (.nd (.lf [11338204121234, 11338204186770, 11338204252306, 11338204317844, 11338204907672, 11338209757328, 11338308651202, 11338308716738]) 346017724 (.lf [11338308782274, 11338308847812, 11338309437640, 11338318153922, 11338318219458, 11338318284994, 11338318350532, 11338318940360]))) 346018036 (.nd (.lf [11338319005904, 11338319071440, 11338319726784, 11338324576448, 11349098760451, 11349098825987, 11349108263171, 11349108328707]) 346347588 (.nd (.lf [11349117765891, 11349117831427, 11349127268613, 11349127334149, 11349156006150, 11349156071686, 11349156137222, 11349156202756]) 346349045 (.lf [11349165508870, 11349165574406, 11349165639942, 11349165705476, 11349212793097, 11349212858633, 11349213415692, 11349213481228])))))) 346352090 (.nd (.nd (.nd (.nd (.lf [11349265287442, 11349265352978, 11349265418514, 11349265484052, 11349266073880, 11349326825793, 11349326891329, 11349327448388]) 346353989 (.lf [11349327513924, 11349328202064, 11349369817474, 11349369883010, 11349369948546, 11349370014084, 11349370603912, 11349371390400])) 346389058 (.nd (.lf [11350476654851, 11350476720387, 11350486157571, 11350486223107, 11350495660291, 11350495725827, 11350505163013, 11350505228549]) 346390805 (.nd (.lf [11350533900550, 11350533966086, 11350534031622, 11350534097156, 11350543403270, 11350543468806, 11350543534342, 11350543599876]) 346392538 (.lf [11350590687497, 11350590753033, 11350591310092, 11350591375628, 11350600190225, 11350600255761, 11350600812820, 11350600878356])))) 346393118 (.nd (.nd (.lf [11350609692945, 11350609758481, 11350610315540, 11350610381076, 11350643181842, 11350643247378, 11350643312914, 11350643378452]) 346394164 (.nd (.lf [11350643968280, 11350644033808, 11350644099344, 11350704720193, 11350704785729, 11350705342788, 11350705408324, 11350706096464]) 346396308 (.lf [11350714222913, 11350714288449, 11350714845508, 11350714911044, 11350715599184, 11350723725633, 11350723791169, 11350724348228]))) 346396619 (.nd (.lf [11350724413764, 11350725101904, 11350747711874, 11350747777410, 11350747842946, 11350747908484, 11350748498312, 11350748563856]) 346397358 (.nd (.lf [11350748629392, 11350749284800, 11350749350336, 11350749415872, 11350818752769, 11350818818305, 11350819375364, 11350819440900]) 346399540 (.lf [11350820129040, 11350820850048, 11351184869890, 11351184935426, 11351194372614, 11351194438150, 11351284615690, 11351284681226]))))) 346413719 (.nd (.nd (.nd (.lf [11351284746762, 11351284812300, 11351294118418, 11351294183954, 11351294249490, 11351294315028, 11351294904856, 11351299754512]) 346417195 (.lf [11351398648386, 11351398713922, 11351398779458, 11351398844996, 11351399434824, 11351408151106, 11351408216642, 11351408282178])) 346417491 (.nd (.lf [11351408347716, 11351408937544, 11351409003088, 11351409068624, 11351409723968, 11351414573632, 11351512681218, 11351512746754]) 346420679 (.nd (.lf [11351512812290, 11351512877828, 11351513467656, 11351514254144, 11352562764290, 11352562829826, 11352572267014, 11352572332550]) 346455765 (.lf [11352662510090, 11352662575626, 11352662641162, 11352662706700, 11352672012818, 11352672078354, 11352672143890, 11352672209428])))) 346456079 (.nd (.nd (.lf [11352672799256, 11352677648912, 11352776542786, 11352776608322, 11352776673858, 11352776739396, 11352777329224, 11352786045506]) 346459537 (.nd (.lf [11352786111042, 11352786176578, 11352786242116, 11352786831944, 11352786897488, 11352786963024, 11352787618368, 11352792468032]) 346462725 (.lf [11352890575618, 11352890641154, 11352890706690, 11352890772228, 11352891362056, 11352892148544, 11352900078338, 11352900143874]))) 346463019 (.nd (.lf [11352900209410, 11352900274948, 11352900864776, 11352900930320, 11352900995856, 11352901651264, 11352901716800, 11352901782336]) 346463087 (.nd (.lf [11352902437632, 11353595447872, 11365633492995, 11365633558531, 11365642995715, 11365643061251, 11365652498435, 11365652563971]) 346852478 (.lf [11365662001157, 11365662066693, 11365690738694, 11365690804230, 11365690869766, 11365690935300, 11365700241414, 11365700306950]))))))

def L21 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11365700372486, 11365700438020, 11365747525641, 11365747591177, 11365748148236, 11365748213772, 11365800019986, 11365800085522]) 346856694 (.lf [11365800151058, 11365800216596, 11365800806424, 11365861558337, 11365861623873, 11365862180932, 11365862246468, 11365862934608])) 346859300 (.nd (.lf [11365885544514, 11365885610050, 11365886330952, 11365887117376, 11365895047234, 11365895112770, 11365895833672, 11365896620096]) 346859880 (.nd (.lf [11365904550018, 11365904615554, 11365904681090, 11365904746628, 11365905336456, 11365906122944, 11365985323266, 11365985388802]) 346862349 (.lf [11365985454338, 11365985519876, 11365986109704, 11365986896192, 11365994826242, 11365994891778, 11365994957314, 11365995022852])))) 346862659 (.nd (.nd (.lf [11365995612680, 11365996399168, 11366004328962, 11366004394498, 11366004460034, 11366004525572, 11366005115400, 11366005901888]) 346865460 (.nd (.lf [11366087396608, 11437545556162, 11437545621698, 11437546342600, 11437546408144, 11437547129024, 11437547194560, 11448575265216]) 349424840 (.lf [11449953159616, 11451751893507, 11451751959043, 11451761396227, 11451761461763, 11451809139206, 11451809204742, 11451818641926]))) 349481772 (.nd (.lf [11451818707462, 11451865926153, 11451865991689, 11451866548748, 11451866614284, 11451875428881, 11451875494417, 11451876051476]) 349483524 (.nd (.lf [11451876117012, 11451918420498, 11451918486034, 11451919206936, 11451919272464, 11451979958849, 11451980024385, 11451980581444]) 349486714 (.lf [11451980646980, 11451981335120, 11451989461569, 11451989527105, 11451990084164, 11451990149700, 11451990837840, 11452003945026]))))) 349487427 (.nd (.nd (.nd (.lf [11452004010562, 11452004731464, 11452004797008, 11452005517888, 11452005583424, 11452013447746, 11452013513282, 11452014234184]) 349487741 (.lf [11452014299728, 11452015020608, 11452015086144, 11452022950530, 11452023016066, 11452023736968, 11452023802512, 11452024523456])) 349488055 (.nd (.lf [11452024588992, 11452093991681, 11452094057217, 11452094614276, 11452094679812, 11452095367952, 11452095826752, 11452095957824]) 349490235 (.nd (.lf [11452096023360, 11452096088960, 11452806924802, 11452806990338, 11452807711240, 11452807776784, 11452808497728, 11452808563264]) 349512002 (.lf [11452809284352, 11453129787907, 11453129853443, 11453139290627, 11453139356163, 11453187033606, 11453187099142, 11453196536326])))) 349523822 (.nd (.nd (.lf [11453196601862, 11453243820553, 11453243886089, 11453244443148, 11453244508684, 11453253323281, 11453253388817, 11453253945876]) 349525574 (.nd (.lf [11453254011412, 11453296314898, 11453296380434, 11453297101336, 11453297166864, 11453357853249, 11453357918785, 11453358475844]) 349528764 (.lf [11453358541380, 11453359229520, 11453367355969, 11453367421505, 11453367978564, 11453368044100, 11453368732240, 11453381839426]))) 349529477 (.nd (.lf [11453381904962, 11453382625864, 11453382691408, 11453383412288, 11453383477824, 11453391342146, 11453391407682, 11453392128584]) 349529791 (.nd (.lf [11453392194128, 11453392915008, 11453392980544, 11453400844930, 11453400910466, 11453401631368, 11453401696912, 11453402417856]) 349530105 (.lf [11453402483392, 11453471886081, 11453471951617, 11453472508676, 11453472574212, 11453473262352, 11453473852224, 11453473917760])))))) 349532287 (.nd (.nd (.nd (.nd (.lf [11453473983360, 11453481388801, 11453481454337, 11453482011396, 11453482076932, 11453482765072, 11453483289408, 11453483354944]) 349532575 (.lf [11453483420480, 11453483486080, 11464861157378, 11464861222914, 11464870660102, 11464870725638, 11464960903178, 11464960968714])) 349882844 (.nd (.lf [11464961034250, 11464961099788, 11465074935874, 11465075001410, 11465075066946, 11465075132484, 11465075722312, 11465109997760]) 349890139 (.nd (.lf [11465200077120, 11465200208192, 11465200273728, 11465207745025, 11465207810561, 11465208367620, 11465208433156, 11465209121296]) 349890429 (.lf [11465209580096, 11465209711168, 11465209776704, 11465209842304, 11465215248896, 11465217247745, 11465217313281, 11465217870340])))) 349890684 (.nd (.nd (.lf [11465217935876, 11465218624016, 11465219213888, 11465219279424, 11465219345024, 11465291074816, 11537442801858, 11537442867394]) 352094831 (.nd (.lf [11537443424456, 11537443489992, 11537444112608, 11537444178144, 11538827348160, 11551668374018, 11551668439554, 11551677876742]) 352529234 (.lf [11551677942278, 11551725619722, 11551725685260, 11551735122442, 11551735187980, 11551782406674, 11551782472210, 11551783029272]))) 352532443 (.nd (.lf [11551783094808, 11551825398306, 11551825463844, 11551826184752, 11551834901026, 11551834966564, 11551835687472, 11551896439362]) 352535904 (.nd (.lf [11551896504898, 11551897061960, 11551897127496, 11551897750112, 11551897815648, 11551925176962, 11551925242500, 11551925963408]) 352536827 (.lf [11551926749888, 11553984187072, 11553998441152, 11554082294274, 11554082359812, 11554083080720, 11554083867200, 11554091436545]))))) 352602890 (.nd (.nd (.nd (.lf [11554091502081, 11554092059140, 11554092124676, 11554092812816, 11554093402688, 11554093468224, 11554093533824, 11554094189056]) 352962567 (.lf [11565877398784, 11567155448064, 11567255260416, 11567255325952, 11567270267904, 11601234429955, 11601234495491, 11601243932675])) 354041870 (.nd (.lf [11601243998211, 11602612324359, 11602612389895, 11602621827079, 11602621892615, 11610228754443, 11610228819979, 11610228885514]) 354316069 (.nd (.lf [11610228951050, 11610238257165, 11610238322701, 11610238388238, 11610238453774, 11610276628494, 11610276694028, 11610979829770]) 354338986 (.lf [11610979895308, 11611606648843, 11611606714379, 11611606779914, 11611606845450, 11611616151565, 11611616217101, 11611616282638])))) 354358409 (.nd (.nd (.lf [11611616348174, 11617769162771, 11617769228307, 11617778665491, 11617778731027, 11617868941337, 11617869006873, 11617869072410]) 354549229 (.nd (.lf [11617869137946, 11617869629468, 11617874479128, 11617878444057, 11617878509593, 11617878575130, 11617878640666, 11623318751267]) 354715540 (.lf [11623318816803, 11623318882338, 11623318947874, 11623328253989, 11623328319525, 11623328385062, 11623328450598, 11623357122598]))) 354716711 (.nd (.lf [11623357188132, 11623366625318, 11623366690852, 11623376128042, 11623376193580, 11623385630762, 11623385696300, 11623432783921]) 354719020 (.nd (.lf [11623432849457, 11623432914994, 11623432980530, 11623433406516, 11623433472052, 11623433537592, 11623433603128, 11623466403890]) 354720046 (.lf [11623466469428, 11623467190320, 11624696645667, 11624696711203, 11624696776738, 11624696842274, 11624706148389, 11624706213925]))))))

def L22 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11624706279462, 11624706344998, 11624735016998, 11624735082532, 11624744519718, 11624744585252, 11624754022442, 11624754087980]) 354759629 (.lf [11624763525162, 11624763590700, 11624810678321, 11624810743857, 11624810809394, 11624810874930, 11624811300916, 11624811366452])) 354761091 (.nd (.lf [11624811431992, 11624811497528, 11625537996834, 11625538062372, 11625538783280, 11634303895619, 11634303961155, 11634313398339]) 355051070 (.nd (.lf [11634313463875, 11634403674185, 11634403739721, 11634403805258, 11634403870794, 11634404362316, 11634409211976, 11634413176905]) 355054115 (.lf [11634413242441, 11634413307978, 11634413373514, 11634493950049, 11634494015585, 11634494081122, 11634494146658, 11634494572644])))) 355056599 (.nd (.nd (.lf [11634494638180, 11634494703720, 11634494769256, 11634495326320, 11634503452769, 11634503518305, 11634503583842, 11634503649378]) 355056887 (.lf [11634504075364, 11634504140900, 11634504206440, 11634504271976, 11634509613152, 11639164536963, 11639164602499, 11639164668034])) 355199119 (.nd (.lf [11639164733570, 11639174039685, 11639174105221, 11639174170758, 11639174236294, 11639202908294, 11639202973828, 11639212411014]) 355200576 (.nd (.lf [11639212476548, 11639221913738, 11639221979276, 11639231416458, 11639231481996, 11639278569617, 11639278635153, 11639278700690]) 355202599 (.lf [11639278766226, 11639279192212, 11639279257748, 11639279323288, 11639279388824, 11639312189586, 11639312255124, 11639312976016]))))) 355203909 (.nd (.nd (.nd (.lf [11639321692322, 11639321757860, 11639322478768, 11639331195042, 11639331260580, 11639331981488, 11639392602305, 11639392667841]) 355206077 (.lf [11639392733378, 11639392798914, 11639393224900, 11639393290436, 11639393355976, 11639393421512, 11639393978576, 11639394044128])) 355206119 (.nd (.lf [11639394109664, 11639416719490, 11639416785028, 11639417505936, 11639418292416, 11650838628867, 11650838694403, 11650848131587]) 355555670 (.nd (.lf [11650848197123, 11650938407433, 11650938472969, 11650938538506, 11650938604042, 11650939095564, 11650943945224, 11650947910153]) 355558715 (.lf [11650947975689, 11650948041226, 11650948106762, 11651028683297, 11651028748833, 11651028814370, 11651028879906, 11651029305892])))) 355561199 (.nd (.nd (.lf [11651029371428, 11651029436968, 11651029502504, 11651030059568, 11651038186017, 11651038251553, 11651038317090, 11651038382626]) 355561487 (.nd (.lf [11651038808612, 11651038874148, 11651038939688, 11651039005224, 11651044346400, 11651137964673, 11651138030209, 11651138095746]) 355564519 (.lf [11651138161282, 11651138587268, 11651138652804, 11651138718344, 11651138783880, 11651139340944, 11651139406496, 11651139472032]))) 355564575 (.nd (.lf [11651139996352, 11651140061824, 11654321375747, 11654321441283, 11654321506818, 11654321572354, 11654330878469, 11654330944005]) 355661957 (.nd (.lf [11654331009542, 11654331075078, 11654359747078, 11654359812612, 11654369249798, 11654369315332, 11654378752522, 11654378818060]) 355663704 (.lf [11654388255242, 11654388320780, 11654435408401, 11654435473937, 11654435539474, 11654435605010, 11654436030996, 11654436096532])))))) 355665166 (.nd (.nd (.nd (.nd (.lf [11654436162072, 11654436227608, 11654469028370, 11654469093908, 11654469814800, 11654478531106, 11654478596644, 11654479317552]) 355666749 (.lf [11654488033826, 11654488099364, 11654488820272, 11654549441089, 11654549506625, 11654549572162, 11654549637698, 11654550063684])) 355668644 (.nd (.lf [11654550129220, 11654550194760, 11654550260296, 11654550817360, 11654550882912, 11654550948448, 11654573558402, 11654573623940]) 355669383 (.nd (.lf [11654574344848, 11654575131328, 11654578309762, 11654578375300, 11654579096208, 11654579882688, 11654663473665, 11654663539201]) 355672107 (.lf [11654663604738, 11654663670274, 11654664096260, 11654664161796, 11654664227336, 11654664292872, 11654664849936, 11654664915488])))) 355672149 (.nd (.nd (.lf [11654664981024, 11654665439808, 11654665505344, 11654665570944, 11654665603712, 11654673336834, 11654673402372, 11654674123280]) 355672452 (.nd (.lf [11654674909760, 11654675696128, 11665090579712, 11666359126272, 11666468375808, 11666468441344, 11666473946112, 11737237489858]) 358192064 (.lf [11737237555394, 11737238112456, 11737238177992, 11737238800608, 11737238866144, 11738622036160, 11751463062018, 11751463127554]))) 358626482 (.nd (.lf [11751472564742, 11751472630278, 11751520307722, 11751520373260, 11751529810442, 11751529875980, 11751577094674, 11751577160210]) 358629691 (.nd (.lf [11751577717272, 11751577782808, 11751620086306, 11751620151844, 11751620872752, 11751629589026, 11751629654564, 11751630375472]) 358633152 (.lf [11751691127362, 11751691192898, 11751691749960, 11751691815496, 11751692438112, 11751692503648, 11751719864962, 11751719930500]))))) 358634053 (.nd (.nd (.nd (.lf [11751720651408, 11751721437888, 11752840956418, 11752841021954, 11752850459142, 11752850524678, 11752898202122, 11752898267660]) 358670279 (.lf [11752907704842, 11752907770380, 11752954989074, 11752955054610, 11752955611672, 11752955677208, 11752964491794, 11752964557330])) 358672031 (.nd (.lf [11752965114392, 11752965179928, 11752997980706, 11752998046244, 11752998767152, 11752998832688, 11753007483426, 11753007548964]) 358673348 (.nd (.lf [11753008269872, 11753008335408, 11753069021762, 11753069087298, 11753069644360, 11753069709896, 11753070332512, 11753070398048]) 358675492 (.lf [11753078524482, 11753078590018, 11753079147080, 11753079212616, 11753079835232, 11753079900768, 11753088027266, 11753088092802])))) 358675801 (.nd (.nd (.lf [11753088649864, 11753088715400, 11753089338016, 11753089403552, 11753097759362, 11753097824900, 11753098545808, 11753098611344]) 358676127 (.nd (.lf [11753099332288, 11753099397824, 11753099463296, 11753183054338, 11753183119874, 11753183676936, 11753183742472, 11753184365088]) 358678724 (.lf [11753184430624, 11753185053312, 11753778875072, 11753793129152, 11753876982274, 11753877047812, 11753877768720, 11753878555200]))) 358784904 (.nd (.lf [11756663736832, 11756663802368, 11767997663235, 11767997728771, 11767997794306, 11767997859842, 11768007165957, 11768007231493]) 359131082 (.nd (.lf [11768007297030, 11768007362566, 11768036034566, 11768036100100, 11768045537286, 11768045602820, 11768055040010, 11768055105548]) 359132829 (.lf [11768064542730, 11768064608268, 11768111695889, 11768111761425, 11768111826962, 11768111892498, 11768112318484, 11768112384020]))))))

def L23 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11768112449560, 11768112515096, 11768145315858, 11768145381396, 11768146102288, 11768154818594, 11768154884132, 11768155605040]) 359135874 (.lf [11768164321314, 11768164386852, 11768165107760, 11768225728577, 11768225794113, 11768225859650, 11768225925186, 11768226351172])) 359137769 (.nd (.lf [11768226416708, 11768226482248, 11768226547784, 11768227104848, 11768227170400, 11768227235936, 11768249845890, 11768249911428]) 359138508 (.nd (.lf [11768250632336, 11768251418816, 11768254597250, 11768254662788, 11768255383696, 11768256170176, 11768349624834, 11768349690372]) 359141553 (.lf [11768350411280, 11768351197760, 11768359127554, 11768359193092, 11768359914000, 11768360700480, 11768451696896, 11801029117955])))) 360138830 (.nd (.nd (.lf [11801029183491, 11801038620675, 11801038686211, 11802407012359, 11802407077895, 11802416515079, 11802416580615, 11810023442443]) 360413315 (.nd (.lf [11810023507979, 11810023573514, 11810023639050, 11810032945165, 11810033010701, 11810033076238, 11810033141774, 11810071316494]) 360414776 (.lf [11810071382028, 11810774517770, 11810774583308, 11811401336843, 11811401402379, 11811401467914, 11811401533450, 11811410839565]))) 360455655 (.nd (.lf [11811410905101, 11811410970638, 11811411036174, 11817563850771, 11817563916307, 11817573353491, 11817573419027, 11817663629337]) 360646475 (.nd (.lf [11817663694873, 11817663760410, 11817663825946, 11817664317468, 11817669167128, 11817673132057, 11817673197593, 11817673263130]) 360646769 (.lf [11817673328666, 11818941745171, 11818941810707, 11818951247891, 11818951313427, 11819041523737, 11819041589273, 11819041654810]))))) 360688529 (.nd (.nd (.nd (.lf [11819041720346, 11819042211868, 11819047061528, 11819051026457, 11819051091993, 11819051157530, 11819051223066, 11823113439267]) 360812790 (.lf [11823113504803, 11823113570338, 11823113635874, 11823122941989, 11823123007525, 11823123073062, 11823123138598, 11823151810598])) 360813961 (.nd (.lf [11823151876132, 11823161313318, 11823161378852, 11823170816042, 11823170881580, 11823180318762, 11823180384300, 11823227471921]) 360816270 (.nd (.lf [11823227537457, 11823227602994, 11823227668530, 11823228094516, 11823228160052, 11823228225592, 11823228291128, 11823236974641]) 360816560 (.lf [11823237040177, 11823237105714, 11823237171250, 11823237597236, 11823237662772, 11823237728312, 11823237793848, 11823261091890])))) 360817296 (.nd (.nd (.lf [11823261157428, 11823261878320, 11823261943856, 11824491333667, 11824491399203, 11824491464738, 11824491530274, 11824500836389]) 360855130 (.nd (.lf [11824500901925, 11824500967462, 11824501032998, 11824529704998, 11824529770532, 11824539207718, 11824539273252, 11824548710442]) 360856591 (.lf [11824548775980, 11824558213162, 11824558278700, 11824605366321, 11824605431857, 11824605497394, 11824605562930, 11824605988916]))) 360858339 (.nd (.lf [11824606054452, 11824606119992, 11824606185528, 11824614869041, 11824614934577, 11824615000114, 11824615065650, 11824615491636]) 360858629 (.nd (.lf [11824615557172, 11824615622712, 11824615688248, 11825332684834, 11825332750372, 11825333471280, 11825333536816, 11834098583619]) 361148030 (.lf [11834098649155, 11834108086339, 11834108151875, 11834198362185, 11834198427721, 11834198493258, 11834198558794, 11834199050316])))))) 361151242 (.nd (.nd (.nd (.nd (.lf [11834203899976, 11834207864905, 11834207930441, 11834207995978, 11834208061514, 11834288638049, 11834288703585, 11834288769122]) 361153834 (.lf [11834288834658, 11834289260644, 11834289326180, 11834289391720, 11834289457256, 11834290014320, 11834298140769, 11834298206305])) 361154122 (.nd (.lf [11834298271842, 11834298337378, 11834298763364, 11834298828900, 11834298894440, 11834298959976, 11834304301152, 11835476478019]) 361190080 (.nd (.lf [11835476543555, 11835485980739, 11835486046275, 11835576256585, 11835576322121, 11835576387658, 11835576453194, 11835576944716]) 361193292 (.lf [11835581794376, 11835585759305, 11835585824841, 11835585890378, 11835585955914, 11835666532449, 11835666597985, 11835666663522])))) 361195884 (.nd (.nd (.lf [11835666729058, 11835667155044, 11835667220580, 11835667286120, 11835667351656, 11835667908720, 11835676035169, 11835676100705]) 361196172 (.nd (.lf [11835676166242, 11835676231778, 11835676657764, 11835676723300, 11835676788840, 11835676854376, 11835682195552, 11838959224963]) 361296365 (.lf [11838959290499, 11838959356034, 11838959421570, 11838968727685, 11838968793221, 11838968858758, 11838968924294, 11838997596294]))) 361297536 (.nd (.lf [11838997661828, 11839007099014, 11839007164548, 11839016601738, 11839016667276, 11839026104458, 11839026169996, 11839073257617]) 361299845 (.nd (.lf [11839073323153, 11839073388690, 11839073454226, 11839073880212, 11839073945748, 11839074011288, 11839074076824, 11839082760337]) 361300135 (.lf [11839082825873, 11839082891410, 11839082956946, 11839083382932, 11839083448468, 11839083514008, 11839083579544, 11839106877586]))))) 361300871 (.nd (.nd (.nd (.lf [11839106943124, 11839107664016, 11839107729552, 11839116380322, 11839116445860, 11839117166768, 11839117232304, 11839125883042]) 361301451 (.lf [11839125948580, 11839126669488, 11839126735024, 11839187290305, 11839187355841, 11839187421378, 11839187486914, 11839187912900])) 361303344 (.nd (.lf [11839187978436, 11839188043976, 11839188109512, 11839188666576, 11839188732128, 11839188797664, 11839196793025, 11839196858561]) 361303617 (.nd (.lf [11839196924098, 11839196989634, 11839197415620, 11839197481156, 11839197546696, 11839197612232, 11839198169296, 11839198234848]) 361303659 (.lf [11839198300384, 11839211407490, 11839211473028, 11839212193936, 11839212259472, 11839212980416, 11839213045952, 11850633316867])))) 361652630 (.nd (.nd (.lf [11850633382403, 11850642819587, 11850642885123, 11850733095433, 11850733160969, 11850733226506, 11850733292042, 11850733783564]) 361655842 (.nd (.lf [11850738633224, 11850742598153, 11850742663689, 11850742729226, 11850742794762, 11850823371297, 11850823436833, 11850823502370]) 361658434 (.lf [11850823567906, 11850823993892, 11850824059428, 11850824124968, 11850824190504, 11850824747568, 11850832874017, 11850832939553]))) 361658722 (.nd (.lf [11850833005090, 11850833070626, 11850833496612, 11850833562148, 11850833627688, 11850833693224, 11850839034400, 11850932652673]) 361661765 (.nd (.lf [11850932718209, 11850932783746, 11850932849282, 11850933275268, 11850933340804, 11850933406344, 11850933471880, 11850934028944]) 361661807 (.lf [11850934094496, 11850934160032, 11850934684352, 11850934749824, 11852011211267, 11852011276803, 11852020713987, 11852020779523]))))))

def L24 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11852110989833, 11852111055369, 11852111120906, 11852111186442, 11852111677964, 11852116527624, 11852120492553, 11852120558089]) 361698017 (.lf [11852120623626, 11852120689162, 11852201265697, 11852201331233, 11852201396770, 11852201462306, 11852201888292, 11852201953828])) 361700501 (.nd (.lf [11852202019368, 11852202084904, 11852202641968, 11852210768417, 11852210833953, 11852210899490, 11852210965026, 11852211391012]) 361700789 (.nd (.lf [11852211456548, 11852211522088, 11852211587624, 11852216928800, 11852310547073, 11852310612609, 11852310678146, 11852310743682]) 361703832 (.lf [11852311169668, 11852311235204, 11852311300744, 11852311366280, 11852311923344, 11852311988896, 11852312054432, 11852312578752])))) 361703877 (.nd (.nd (.lf [11852312644224, 11854116063747, 11854116129283, 11854116194818, 11854116260354, 11854125566469, 11854125632005, 11854125697542]) 361759209 (.lf [11854125763078, 11854154435078, 11854154500612, 11854163937798, 11854164003332, 11854173440522, 11854173506060, 11854182943242])) 361760956 (.nd (.lf [11854183008780, 11854230096401, 11854230161937, 11854230227474, 11854230293010, 11854230718996, 11854230784532, 11854230850072]) 361762418 (.nd (.lf [11854230915608, 11854239599121, 11854239664657, 11854239730194, 11854239795730, 11854240221716, 11854240287252, 11854240352792]) 361762708 (.lf [11854240418328, 11854263716370, 11854263781908, 11854264502800, 11854264568336, 11854273219106, 11854273284644, 11854274005552]))))) 361763735 (.nd (.nd (.nd (.lf [11854274071088, 11854282721826, 11854282787364, 11854283508272, 11854283573808, 11854344129089, 11854344194625, 11854344260162]) 361765879 (.lf [11854344325698, 11854344751684, 11854344817220, 11854344882760, 11854344948296, 11854345505360, 11854345570912, 11854345636448])) 361766163 (.nd (.lf [11854353631809, 11854353697345, 11854353762882, 11854353828418, 11854354254404, 11854354319940, 11854354385480, 11854354451016]) 361766205 (.nd (.lf [11854355008080, 11854355073632, 11854355139168, 11854368246402, 11854368311940, 11854369032848, 11854369098384, 11854369819328]) 361766659 (.lf [11854369884864, 11854372997762, 11854373063300, 11854373784208, 11854373849744, 11854374570688, 11854374636224, 11854458161665])))) 361769355 (.nd (.nd (.lf [11854458227201, 11854458292738, 11854458358274, 11854458784260, 11854458849796, 11854458915336, 11854458980872, 11854459537936]) 361769397 (.nd (.lf [11854459603488, 11854459669024, 11854460127808, 11854460193344, 11854460258944, 11854460291712, 11857245243904, 11857245309440]) 362157228 (.lf [11867168049155, 11867168114691, 11867177551875, 11867177617411, 11867267827721, 11867267893257, 11867267958794, 11867268024330]))) 362160294 (.nd (.lf [11867268515852, 11867273365512, 11867277330441, 11867277395977, 11867277461514, 11867277527050, 11867358103585, 11867358169121]) 362163032 (.nd (.lf [11867358234658, 11867358300194, 11867358726180, 11867358791716, 11867358857256, 11867358922792, 11867359479856, 11867367606305]) 362163320 (.lf [11867367671841, 11867367737378, 11867367802914, 11867368228900, 11867368294436, 11867368359976, 11867368425512, 11867373766688])))))) 362165990 (.nd (.nd (.nd (.nd (.lf [11867455162560, 11867467384961, 11867467450497, 11867467516034, 11867467581570, 11867468007556, 11867468073092, 11867468138632]) 362166388 (.lf [11867468204168, 11867468761232, 11867468826784, 11867468892320, 11867469416640, 11867469482112, 11867562412545, 11867562478081])) 362169282 (.nd (.lf [11867563035140, 11867563100676, 11867563788816, 11867564378688, 11867564444224, 11867564509824, 11867571915265, 11867571980801]) 362169557 (.nd (.lf [11867572046338, 11867572111874, 11867572537860, 11867572603396, 11867572668936, 11867572734472, 11867573291536, 11867573357088]) 362169599 (.lf [11867573422624, 11867573881408, 11867573946944, 11867574012544, 11867574045312, 11867655375104, 11898859620355, 11898859685891])))) 363124668 (.nd (.nd (.lf [11898869123075, 11898869188611, 11900237514755, 11900237580291, 11900247017475, 11900247083011, 11911949617163, 11911949682699]) 363524143 (.nd (.lf [11911959119883, 11911959185419, 11911968622603, 11911968688139, 11911978125323, 11911978190859, 11912058898441, 11912058963977]) 363527192 (.lf [11912059029514, 11912059095050, 11913327511563, 11913327577099, 11913337014283, 11913337079819, 11913346517003, 11913346582539]))) 363566773 (.nd (.lf [11913356019723, 11913356085259, 11914130491401, 11914130556937, 11926417508387, 11926417573923, 11926427011107, 11926427076643]) 363965958 (.nd (.lf [11926436513827, 11926436579363, 11926436644898, 11926436710434, 11926446016547, 11926446082083, 11926446147618, 11926446213154]) 363968423 (.lf [11926517286953, 11926517352489, 11926517418026, 11926517483562, 11926517975084, 11926522824744, 11926526789673, 11926526855209]))))) 363968717 (.nd (.nd (.nd (.lf [11926526920746, 11926526986282, 11926536292393, 11926536357929, 11926536423466, 11926536489002, 11926536554538, 11926536620074]) 363969028 (.lf [11926537111592, 11926541961256, 11926545795113, 11926545860649, 11926545926186, 11926545991722, 11926546057258, 11926546122794])) 363971468 (.nd (.lf [11926617065505, 11926617131041, 11926617196578, 11926617262114, 11926617688100, 11926617753636, 11926617819176, 11926617884712]) 363992928 (.nd (.lf [11927320266785, 11927320332321, 11927320397858, 11927320463394, 11927320528930, 11927320594466, 11927320954916, 11927321085992]) 363992955 (.lf [11927321151528, 11927321217064, 11927795402787, 11927795468323, 11927804905507, 11927804971043, 11927814408227, 11927814473763])))) 364008012 (.nd (.nd (.lf [11927814539298, 11927814604834, 11927823910947, 11927823976483, 11927824042018, 11927824107554, 11927895181353, 11927895246889]) 364010477 (.nd (.lf [11927895312426, 11927895377962, 11927895869484, 11927900719144, 11927904684073, 11927904749609, 11927904815146, 11927904880682]) 364011053 (.lf [11927914186793, 11927914252329, 11927914317866, 11927914383402, 11927914448938, 11927914514474, 11927919855656, 11927923689513]))) 364011345 (.nd (.lf [11927923755049, 11927923820586, 11927923886122, 11927923951658, 11927924017194, 11939507505283, 11939507570819, 11939517008003]) 364365145 (.nd (.lf [11939517073539, 11939526510723, 11939526576259, 11939526641794, 11939526707330, 11939536013443, 11939536078979, 11939536144514]) 364365729 (.lf [11939536210050, 11939607283849, 11939607349385, 11939607414922, 11939607480458, 11939607971980, 11939612821640, 11939616786569]))))))

def L25 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [11939616852105, 11939616917642, 11939616983178, 11939626289289, 11939626354825, 11939626420362, 11939626485898, 11939626551434]) 364368488 (.lf [11939626616970, 11939627108488, 11939631958152, 11939635792009, 11939635857545, 11939635923082, 11939635988618, 11939636054154])) 364368778 (.nd (.lf [11939636119690, 11939697559713, 11939697625249, 11939697690786, 11939697756322, 11939698182308, 11939698247844, 11939698313384]) 364370678 (.nd (.lf [11939698378920, 11939698935984, 11939707062433, 11939707127969, 11939707193506, 11939707259042, 11939707685028, 11939707750564]) 364370966 (.lf [11939707816104, 11939707881640, 11939713222816, 11939716565153, 11939716630689, 11939716696226, 11939716761762, 11939716827298])))) 364371243 (.nd (.nd (.lf [11939716892834, 11939717187748, 11939717253284, 11939717318824, 11939717384360, 11939717449896, 11939717515432, 11939718072480]) 364371523 (.nd (.lf [11939726067873, 11939726133409, 11939726198946, 11939726264482, 11939726330018, 11939726395554, 11939726756004, 11939726821544]) 364371548 (.lf [11939726887080, 11939726952616, 11939727018152, 11939732359328, 11939806840961, 11939806906497, 11939806972034, 11939807037570]))) 364374007 (.nd (.lf [11939807463556, 11939807529092, 11939807594632, 11939807660168, 11939808217232, 11939808282784, 11939808348320, 11939808938112]) 364406903 (.nd (.lf [11940885399683, 11940885465219, 11940894902403, 11940894967939, 11940904405123, 11940904470659, 11940904536194, 11940904601730]) 364407773 (.lf [11940913907843, 11940913973379, 11940914038914, 11940914104450, 11940985178249, 11940985243785, 11940985309322, 11940985374858]))))) 364409969 (.nd (.nd (.nd (.lf [11940985866380, 11940990716040, 11940994680969, 11940994746505, 11940994812042, 11940994877578, 11941004183689, 11941004249225]) 364410532 (.lf [11941004314762, 11941004380298, 11941004445834, 11941004511370, 11941005002888, 11941009852552, 11941013686409, 11941013751945])) 364410822 (.nd (.lf [11941013817482, 11941013883018, 11941013948554, 11941014014090, 11941075454113, 11941075519649, 11941075585186, 11941075650722]) 364412722 (.nd (.lf [11941076076708, 11941076142244, 11941076207784, 11941076273320, 11941076830384, 11941084956833, 11941085022369, 11941085087906]) 364412999 (.lf [11941085153442, 11941085579428, 11941085644964, 11941085710504, 11941085776040, 11941091117216, 11941094459553, 11941094525089])))) 364413287 (.nd (.nd (.lf [11941094590626, 11941094656162, 11941094721698, 11941094787234, 11941095082148, 11941095147684, 11941095213224, 11941095278760]) 364413310 (.nd (.lf [11941095344296, 11941095409832, 11941103962273, 11941104027809, 11941104093346, 11941104158882, 11941104224418, 11941104289954]) 364413594 (.lf [11941104650404, 11941104715944, 11941104781480, 11941104847016, 11941104912552, 11941110253728, 11941878433921, 11941878499457]))) 364437212 (.nd (.lf [11941878564994, 11941878630530, 11941878696066, 11941878761602, 11941879056516, 11941879122052, 11941879187592, 11941879253128]) 364437235 (.nd (.lf [11941879318664, 11941879384200, 11941879810192, 11941879941280, 11941880006816, 11941880072352, 11954260740738, 11954260806274]) 364815105 (.lf [11954261363336, 11954261428872, 11954262051488, 11954262117024, 11954281548416, 11954281646720, 11954291051136, 11955353291267])))))) 364848430 (.nd (.nd (.nd (.nd (.lf [11955353356803, 11955362793987, 11955362859523, 11955372296707, 11955372362243, 11955372427778, 11955372493314, 11955381799427]) 364849300 (.lf [11955381864963, 11955381930498, 11955381996034, 11955453069833, 11955453135369, 11955453200906, 11955453266442, 11955453757964])) 364851642 (.nd (.lf [11955458607624, 11955462572553, 11955462638089, 11955462703626, 11955462769162, 11955472075273, 11955472140809, 11955472206346]) 364852059 (.nd (.lf [11955472271882, 11955472337418, 11955472402954, 11955472894472, 11955477744136, 11955481577993, 11955481643529, 11955481709066]) 364852349 (.lf [11955481774602, 11955481840138, 11955481905674, 11955543345697, 11955543411233, 11955543476770, 11955543542306, 11955543968292])))) 364854249 (.nd (.nd (.lf [11955544033828, 11955544099368, 11955544164904, 11955544721968, 11955552848417, 11955552913953, 11955552979490, 11955553045026]) 364854537 (.nd (.lf [11955553471012, 11955553536548, 11955553602088, 11955553667624, 11955559008800, 11955562351137, 11955562416673, 11955562482210]) 364854814 (.lf [11955562547746, 11955562613282, 11955562678818, 11955562973732, 11955563039268, 11955563104808, 11955563170344, 11955563235880]))) 364854837 (.nd (.lf [11955563301416, 11955563858464, 11955571853857, 11955571919393, 11955571984930, 11955572050466, 11955572116002, 11955572181538]) 364855119 (.nd (.lf [11955572541988, 11955572607528, 11955572673064, 11955572738600, 11955572804136, 11955578145312, 11955652627073, 11955652692609]) 364857567 (.lf [11955652758146, 11955652823682, 11955653249668, 11955653315204, 11955653380744, 11955653446280, 11955654003344, 11955654068896]))))) 364857609 (.nd (.nd (.nd (.lf [11955654134432, 11955654724224, 11955662129793, 11955662195329, 11955662260866, 11955662326402, 11955662391938, 11955662457474]) 364857872 (.lf [11955662752388, 11955662817924, 11955662883464, 11955662949000, 11955663014536, 11955663080072, 11955663506064, 11955663571616])) 364857899 (.nd (.lf [11955663637152, 11955663702688, 11955663768224, 11955664226944, 11955669109376, 11955671632513, 11955671698049, 11955671763586]) 364858149 (.nd (.lf [11955671829122, 11955671894658, 11955671960194, 11955672255108, 11955672320644, 11955672386184, 11955672451720, 11955672517256]) 364858172 (.lf [11955672582792, 11955673008784, 11955673074336, 11955673139872, 11955673205408, 11955673270944, 11968241699328, 11968859474432])))) 365280754 (.nd (.nd (.lf [11969519749888, 11969557989888, 11969558022656, 11969619560704, 11969619626496, 11969634568192, 12036668196994, 12036668262530]) 367330252 (.nd (.lf [12036677699714, 12036677765250, 12036767975562, 12036768041098, 12036768106634, 12036768172170, 12036768663688, 12036773513352]) 367333297 (.lf [12036777478282, 12036777543818, 12036777609354, 12036777674890, 12036858251426, 12036858316962, 12036858382498, 12036858448034]))) 367335781 (.nd (.lf [12036858874024, 12036858939560, 12036859005096, 12036859070632, 12036859627680, 12036867754146, 12036867819682, 12036867885218]) 367336058 (.nd (.lf [12036867950754, 12036868376744, 12036868442280, 12036868507816, 12036868573352, 12036873914528, 12040379009154, 12040379074690]) 367443211 (.lf [12040379140226, 12040379205762, 12040379631752, 12040379697288, 12040379762824, 12040379828360, 12040380319904, 12040380385440]))))))

def L26 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [12040380450976, 12040380516512, 12040390445184, 12041093646464, 12041756903554, 12041756969090, 12041757034626, 12041757100162]) 367485276 (.lf [12041757526152, 12041757591688, 12041757657224, 12041757722760, 12041758214304, 12041758279840, 12041758345376, 12041758410912])) 367834558 (.nd (.lf [12053202799107, 12053202864643, 12053202930178, 12053202995714, 12053212301827, 12053212367363, 12053212432898, 12053212498434]) 367837603 (.nd (.lf [12053302577673, 12053302643209, 12053302708746, 12053302774282, 12053302839818, 12053302905354, 12053303396872, 12053308246536]) 367837893 (.lf [12053312080393, 12053312145929, 12053312211466, 12053312277002, 12053312342538, 12053312408074, 12053392853537, 12053392919073])))) 367840362 (.nd (.nd (.lf [12053392984610, 12053393050146, 12053393115682, 12053393181218, 12053393476132, 12053393541668, 12053393607208, 12053393672744]) 367840385 (.lf [12053393738280, 12053393803816, 12053394360864, 12053402356257, 12053402421793, 12053402487330, 12053402552866, 12053402618402])) 367840658 (.nd (.lf [12053402683938, 12053403044388, 12053403109928, 12053403175464, 12053403241000, 12053403306536, 12053408647712, 12053492632193]) 367843405 (.nd (.lf [12053492697729, 12053492763266, 12053492828802, 12053492894338, 12053492959874, 12053493254788, 12053493320324, 12053493385864]) 367843428 (.lf [12053493451400, 12053493516936, 12053493582472, 12053494008464, 12053494074016, 12053494139552, 12053494205088, 12053494270624]))))) 367843467 (.nd (.nd (.nd (.lf [12053494729344, 12053494762112, 12053499611776, 12053502134913, 12053502200449, 12053502265986, 12053502331522, 12053502397058]) 367843703 (.lf [12053502462594, 12053502757508, 12053502823044, 12053502888584, 12053502954120, 12053503019656, 12053503085192, 12053503511184])) 367843737 (.nd (.lf [12053503576736, 12053503642272, 12053503707808, 12053503773344, 12054846900866, 12054846966402, 12054847031938, 12054847097474]) 367884751 (.nd (.lf [12054847523464, 12054847589000, 12054847654536, 12054847720072, 12054848211616, 12054848277152, 12054848342688, 12054848408224]) 367885081 (.lf [12054858336896, 12054867839616, 12054877342336, 12067454880256, 12068723428096, 12068761602560, 12068761700864, 12068832676096])))) 368311546 (.nd (.nd (.lf [12068832741888, 12068838246400, 12069440981504, 12154860966400, 12156143178368, 12156238860800, 12157521073280, 12157630322304]) 371021435 (.nd (.lf [12157630387840, 12158324053632, 12158898967680, 12159008216704, 12159008282240, 12159017784960, 12159027254400, 12159027319936]) 371064088 (.lf [12159028041216, 12159028106752, 12167352228352, 12168620776192, 12168730024192, 12168730089984, 12168735594496, 12169338329600]))) 371378735 (.nd (.lf [12169338395136, 12169347832320, 12169347897856, 12169998670592, 12170017806848, 12170032060928, 12170107918592, 12170107984384]) 371402389 (.nd (.lf [12170113488896, 12170117487104, 12170725792256, 12255451976192, 12256734188160, 12256829870592, 12257537169024, 12258112083072]) 374090939 (.lf [12258211894912, 12258211960448, 12259489977472, 12259589789312, 12259589854848, 12259599357568, 12259608761472, 12259608827008])))))) 374133592 (.nd (.nd (.nd (.nd (.lf [12259609548288, 12259609613824, 12267933735424, 12268551510528, 12268551576064, 12268561013248, 12268561078784, 12269211785984]) 374429675 (.lf [12269311596800, 12269311662592, 12269326604288, 12269938973184, 12270589680384, 12270608816640, 12270613568000, 12270689491200])) 374471727 (.nd (.lf [12270689556992, 12270699059712, 12270704498688, 12354655654400, 12355937866368, 12356033548800, 12357315761280, 12357425010304]) 377118685 (.nd (.lf [12357425075840, 12358118741632, 12358693655680, 12358802904704, 12358802970240, 12358812472960, 12358821942400, 12358822007936]) 377161338 (.lf [12358822729216, 12358822794752, 12367146916352, 12368415464192, 12368524712192, 12368524777984, 12368530282496, 12369133017600])))) 377475985 (.nd (.nd (.lf [12369133083136, 12369142520320, 12369142585856, 12369793358592, 12369812494848, 12369826748928, 12369902606592, 12369902672384]) 377499639 (.nd (.lf [12369908176896, 12369912175104, 12370520480256, 12455246664192, 12456528876160, 12456624558592, 12457331857024, 12457906771072]) 380188189 (.lf [12458006582912, 12458006648448, 12459284665472, 12459384477312, 12459384542848, 12459394045568, 12459403449472, 12459403515008]))) 380230842 (.nd (.lf [12459404236288, 12459404301824, 12467728423424, 12468346198528, 12468346264064, 12468355701248, 12468355766784, 12469006473984]) 380526925 (.nd (.lf [12469106284800, 12469106350592, 12469121292288, 12469733661184, 12470384368384, 12470403504640, 12470408256000, 12470484179200]) 380568977 (.lf [12470484244992, 12470493747712, 12470499186688, 12554450342400, 12555732554368, 12555828236800, 12557110449280, 12557219698304]))))) 383215935 (.nd (.nd (.nd (.lf [12557219763840, 12557913429632, 12558488343680, 12558507480192, 12558597592704, 12558597658240, 12558607160960, 12559885374592]) 383300617 (.lf [12559994623104, 12559994688640, 12560688354432, 12561263268992, 12561372517504, 12561372583040, 12561382085760, 12561391555712])) 383343250 (.nd (.lf [12561391621248, 12561392342016, 12561392407552, 12568927705600, 12568927771136, 12568937208320, 12568937273856, 12569716529664]) 383597307 (.nd (.lf [12569716562432, 12569716627968, 12570315168256, 12571583058048, 12571678740992, 12571701843072, 12571701908608, 12571711345792]) 383658185 (.lf [12571711411328, 12571778554368, 12571778619904, 12571788122624, 12572960952448, 12573056635392, 12573079737472, 12573079803008])))) 383700233 (.nd (.nd (.lf [12573089240192, 12573089305728, 12573156448768, 12573156514304, 12573166017024, 12655041352192, 12656323564160, 12656419246592]) 386264848 (.nd (.lf [12657126545024, 12657701459072, 12657801270912, 12657801336448, 12659079353472, 12659098489984, 12659179165312, 12659179230848]) 386327781 (.lf [12659188733568, 12659901469824, 12660476384384, 12660576195712, 12660576261248, 12661854278784, 12661954090112, 12661954155648]))) 386412465 (.nd (.lf [12661963658368, 12661973062784, 12661973128320, 12661973849088, 12661973914624, 12668140886528, 12668140952064, 12668150389248]) 386601271 (.nd (.lf [12668150454784, 12669528349184, 12670298036736, 12670298135040, 12670298200576, 12670786736256, 12670882419200, 12670915024000]) 386685641 (.lf [12670915089536, 12670924526720, 12670924592256, 12670991669760, 12670991735296, 12671001238016, 12672164630656, 12672260313600]))))))

def L27 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [12672292918400, 12672292983936, 12672302421120, 12672302486656, 12672369564160, 12672369629696, 12672379132416, 12754245030400]) 389267799 (.lf [12755527242368, 12755622924800, 12756905137280, 12757014386304, 12757014451840, 12757708117632, 12758283031680, 12758302168192])) 389355233 (.nd (.lf [12758392280704, 12758392346240, 12758401848960, 12759680062592, 12759789311104, 12759789376640, 12760483042432, 12761057956992]) 389439917 (.nd (.lf [12761167205504, 12761167271040, 12761176773760, 12761186243712, 12761186309248, 12761187030016, 12761187095552, 12768722393600]) 389670485 (.lf [12768722459136, 12768731896320, 12768731961856, 12769511217664, 12769511250432, 12769511315968, 12770109856256, 12771377746048])))) 389754438 (.nd (.nd (.lf [12771473428992, 12771496531072, 12771496596608, 12771506033792, 12771506099328, 12771573242368, 12771573307904, 12771582810624]) 389793568 (.nd (.lf [12772755640448, 12772851323392, 12772874425472, 12772874491008, 12772883928192, 12772883993728, 12772951136768, 12772951202304]) 389799826 (.lf [12772960705024, 12854836040192, 12856118252160, 12856213934592, 12856921233024, 12857496147072, 12857595958912, 12857596024448]))) 392421693 (.nd (.lf [12858874041472, 12858893177984, 12858973853312, 12858973918848, 12858983421568, 12859696157824, 12860271072384, 12860370883712]) 392467375 (.nd (.lf [12860370949248, 12861648966784, 12861748778112, 12861748843648, 12861758346368, 12861767750784, 12861767816320, 12861768537088]) 392510028 (.lf [12861768602624, 12867935574528, 12867935640064, 12867945077248, 12867945142784, 12869323037184, 12870092724736, 12870092823040]))))) 392764065 (.nd (.nd (.nd (.lf [12870092888576, 12870581424256, 12870677107200, 12870709712000, 12870709777536, 12870719214720, 12870719280256, 12870786357760]) 392785230 (.lf [12870786423296, 12870795926016, 12871959318656, 12872055001600, 12872087606400, 12872087671936, 12872097109120, 12872097174656])) 392827278 (.nd (.lf [12872164252160, 12872164317696, 12872173820416, 12955431277184, 12956699825280, 12956809074304, 12956809139840, 12956814644736]) 395449149 (.nd (.lf [12958077719680, 12958096856192, 12958186968704, 12958187034240, 12958192539136, 12958196536960, 12959474750592, 12959583999104]) 395495119 (.lf [12959584064640, 12960277730432, 12960852644992, 12960871781632, 12960961893504, 12960961959040, 12960971461760, 12962249676032])))) 395579801 (.nd (.nd (.lf [12962358924544, 12962358990080, 12963052655872, 12963627571456, 12963736820992, 12963736886528, 12963746389248, 12963755859200]) 395622434 (.nd (.lf [12963755924736, 12963756645376, 12963756710912, 12971172434048, 12971272245888, 12971272311424, 12971281814144, 12971291219072]) 395852395 (.lf [12971291284608, 12971292005888, 12971292071424, 12971300721792, 12971300787328, 12971301508608, 12971301574144, 12972550328448]))) 395893864 (.nd (.lf [12972650140288, 12972650205824, 12972659708544, 12972669113472, 12972669179008, 12972669900288, 12972669965824, 12972678616192]) 395894735 (.nd (.lf [12972678681728, 12972679403008, 12972679468544, 12973928222848, 12973947359360, 12974028034688, 12974028100224, 12974037602944]) 395937077 (.lf [12974066144384, 12974066209920, 12974075647104, 12974075712640, 12974142066816, 12974142132352, 12974151569536, 12974151635072])))))) 395974918 (.nd (.nd (.nd (.nd (.lf [12975306117248, 12975325253760, 12975405929088, 12975405994624, 12975415497344, 12975444038784, 12975444104320, 12975453541504]) 395979419 (.lf [12975453607040, 12975519961216, 12975520026752, 12975529463936, 12975529529472, 13056012784256, 13057290835072, 13057390646912])) 398479941 (.nd (.lf [13057390712448, 13057405654528, 13058668729472, 13058687865984, 13058768541312, 13058768606848, 13058778109568, 13058783548928]) 398544032 (.nd (.lf [13059490845824, 13060065760384, 13060165571712, 13060165637248, 13061443654784, 13061462791424, 13061543466112, 13061543531648]) 398606965 (.lf [13061553034368, 13062265771264, 13062840685824, 13062940497152, 13062940562688, 13064218581248, 13064318393600, 13064318459136])))) 398691649 (.nd (.nd (.lf [13064327961856, 13064337366272, 13064337431808, 13064338152448, 13064338217984, 13070376112256, 13070485361280, 13070485426816]) 398879850 (.nd (.lf [13070494929536, 13070504400000, 13070504465536, 13070505186816, 13070505252352, 13070513902720, 13070513968256, 13070514689536]) 398880455 (.lf [13070514755072, 13071754006656, 13071863255680, 13071863321216, 13071872823936, 13071882294400, 13071882359936, 13071883081216]))) 398922215 (.nd (.lf [13071883146752, 13071891797120, 13071891862656, 13071892583936, 13071892649472, 13073131901056, 13073151037568, 13073241150080]) 398963660 (.nd (.lf [13073241215616, 13073250718336, 13073279325312, 13073279390848, 13073288828032, 13073288893568, 13073355182208, 13073355247744]) 398967428 (.lf [13073364684928, 13073364750464, 13074509795456, 13074528931968, 13074619044480, 13074619110016, 13074628612736, 13074657219712]))))) 399006875 (.nd (.nd (.nd (.lf [13074657285248, 13074666722432, 13074666787968, 13074733076608, 13074733142144, 13074742579328, 13074742644864, 13155225969280]) 401504349 (.lf [13156494517376, 13156603766400, 13156603831936, 13156609336832, 13157872411776, 13157891548288, 13157981660800, 13157981726336])) 401549903 (.nd (.lf [13157987231232, 13157991229056, 13159269442688, 13159378691200, 13159378756736, 13160072422528, 13160647337088, 13160666473728]) 401634417 (.nd (.lf [13160756585600, 13160756651136, 13160766153856, 13162044368128, 13162153616640, 13162153682176, 13162847347968, 13163422263552]) 401719101 (.lf [13163531513088, 13163531578624, 13163541081344, 13163550551296, 13163550616832, 13163551337472, 13163551403008, 13170967130240])))) 401949064 (.nd (.nd (.lf [13171066942080, 13171067007616, 13171076510336, 13171085915264, 13171085980800, 13171086702080, 13171086767616, 13171095417984]) 401949935 (.nd (.lf [13171095483520, 13171096204800, 13171096270336, 13172345024640, 13172444836480, 13172444902016, 13172454404736, 13172463809664]) 401991695 (.lf [13172463875200, 13172464596480, 13172464662016, 13172473312384, 13172473377920, 13172474099200, 13172474164736, 13173722919040]))) 402030702 (.nd (.lf [13173742055552, 13173822730880, 13173822796416, 13173832299136, 13173860840576, 13173860906112, 13173870343296, 13173870408832]) 402036644 (.nd (.lf [13173936763008, 13173936828544, 13173946265728, 13173946331264, 13175100813440, 13175119949952, 13175200625280, 13175200690816]) 402075506 (.lf [13175210193536, 13175238734976, 13175238800512, 13175248237696, 13175248303232, 13175314657408, 13175314722944, 13175324160128]))))))

def L28 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [13175324225664, 13255807476352, 13257085527168, 13257185339008, 13257185404544, 13257200346624, 13258463421568, 13258482558080]) 404619239 (.lf [13258563233408, 13258563298944, 13258572801664, 13258578241024, 13259285537920, 13259860452480, 13259960263808, 13259960329344])) 404700877 (.nd (.lf [13261238346880, 13261257483520, 13261338158208, 13261338223744, 13261347726464, 13262060463360, 13262635377920, 13262735189248]) 404746559 (.nd (.lf [13262735254784, 13264013273344, 13264113085696, 13264113151232, 13264122653952, 13264132058368, 13264132123904, 13264132844544]) 404789212 (.lf [13264132910080, 13270170808448, 13270280057472, 13270280123008, 13270289625728, 13270299096192, 13270299161728, 13270299883008])))) 404977415 (.nd (.nd (.lf [13270299948544, 13270308598912, 13270308664448, 13270309385728, 13270309451264, 13271548702848, 13271657951872, 13271658017408]) 405019150 (.lf [13271667520128, 13271676990592, 13271677056128, 13271677777408, 13271677842944, 13271686493312, 13271686558848, 13271687280128])) 405019755 (.nd (.lf [13271687345664, 13272926597248, 13272945733760, 13273035846272, 13273035911808, 13273045414528, 13273074021504, 13273074087040]) 405062363 (.nd (.lf [13273083524224, 13273083589760, 13273149878400, 13273149943936, 13273159381120, 13273159446656, 13274304491648, 13274323628160]) 405102958 (.lf [13274413740672, 13274413806208, 13274423308928, 13274451915904, 13274451981440, 13274461418624, 13274461484160, 13274527772800]))))) 405106440 (.nd (.nd (.nd (.lf [13274527838336, 13274537275520, 13274537341056, 13357795583104, 13359064130688, 13359173379200, 13359173444736, 13359178949632]) 407728333 (.lf [13360442025088, 13360461161728, 13360551273600, 13360551339136, 13360556844032, 13360560841856, 13361839056128, 13361948304640])) 407774303 (.nd (.lf [13361948370176, 13362642035968, 13363216951552, 13363236088064, 13363326201088, 13363326266624, 13363335769344, 13364613982464]) 407858985 (.nd (.lf [13364723232000, 13364723297536, 13365416962304, 13365991876864, 13366101126400, 13366101191936, 13366110693632, 13366120163584]) 407901618 (.lf [13366120229120, 13366120950784, 13366121015296, 13373536743552, 13373636555904, 13373636621440, 13373646124160, 13373655528576])))) 408131579 (.nd (.nd (.lf [13373655594112, 13373656314880, 13373656380416, 13373665031296, 13373665096832, 13373665817600, 13373665883136, 13374914637952]) 408173048 (.nd (.lf [13375014450304, 13375014515840, 13375024018560, 13375033422976, 13375033488512, 13375034209280, 13375034274816, 13375042925696]) 408173919 (.lf [13375042991232, 13375043712000, 13375043777536, 13376292532352, 13376311668992, 13376392344704, 13376392410240, 13376401912960]))) 408216261 (.nd (.lf [13376430454016, 13376430519552, 13376439957760, 13376440023296, 13376506376320, 13376506441856, 13376515879040, 13376515944576]) 408254102 (.nd (.lf [13377670422656, 13377689559296, 13377770235008, 13377770300544, 13377779803264, 13377808344320, 13377808409856, 13377817848064]) 408258603 (.lf [13377817913600, 13377884270720, 13377884336256, 13377893773440, 13377893838976, 13458377090176, 13459655140480, 13459754951808])))))) 410759125 (.nd (.nd (.nd (.nd (.lf [13459755017344, 13459769959424, 13461033034880, 13461052171520, 13461132846208, 13461132911744, 13461142414464, 13461147853824]) 410823216 (.lf [13461855151360, 13462430065920, 13462529877248, 13462529942784, 13463807961344, 13463827097856, 13463907773696, 13463907839232])) 410886149 (.nd (.lf [13463917341952, 13464630077696, 13465204992256, 13465304804608, 13465304870144, 13466582886656, 13466682699008, 13466682764544]) 410970833 (.nd (.lf [13466692266240, 13466701670656, 13466701736192, 13466702457856, 13466702522368, 13472740421760, 13472849671296, 13472849736832]) 411159034 (.lf [13472859239552, 13472868709504, 13472868775040, 13472869495808, 13472869561344, 13472878212224, 13472878277760, 13472878998528])))) 411159639 (.nd (.nd (.lf [13472879064064, 13474118316160, 13474227565696, 13474227631232, 13474237133952, 13474246603904, 13474246669440, 13474247390208]) 411201399 (.nd (.lf [13474247455744, 13474256106624, 13474256172160, 13474256892928, 13474256958464, 13475496210560, 13475515347200, 13475605460096]) 411242844 (.lf [13475605525632, 13475615028352, 13475643634944, 13475643700480, 13475653138688, 13475653204224, 13475719491712, 13475719557248]))) 411246612 (.nd (.lf [13475728994432, 13475729059968, 13476874100864, 13476893237504, 13476983350400, 13476983415936, 13476992918656, 13477021525248]) 411286059 (.nd (.lf [13477021590784, 13477031028992, 13477031094528, 13477097386112, 13477097451648, 13477106888832, 13477106954368, 13557590271104]) 413783533 (.lf [13558858818688, 13558968067200, 13558968132736, 13558973637632, 13560236713088, 13560255849728, 13560345961600, 13560346027136]))))) 413829087 (.nd (.nd (.nd (.lf [13560351532032, 13560355529856, 13561633744128, 13561742992640, 13561743058176, 13562436723968, 13563011639552, 13563030776064]) 413913601 (.lf [13563120889088, 13563120954624, 13563130457344, 13564408670464, 13564517920000, 13564517985536, 13565211650304, 13565786564864])) 413998285 (.nd (.lf [13565895814400, 13565895879936, 13565905381632, 13565914851584, 13565914917120, 13565915638784, 13565915703296, 13573331431552]) 414228248 (.nd (.lf [13573431243904, 13573431309440, 13573440812160, 13573450216576, 13573450282112, 13573451002880, 13573451068416, 13573459719296]) 414229119 (.lf [13573459784832, 13573460505600, 13573460571136, 13574709325952, 13574809138304, 13574809203840, 13574818706560, 13574828110976])))) 414270879 (.nd (.nd (.lf [13574828176512, 13574828897280, 13574828962816, 13574837613696, 13574837679232, 13574838400000, 13574838465536, 13576087220352]) 414309886 (.nd (.lf [13576106356992, 13576187032704, 13576187098240, 13576196600960, 13576225142016, 13576225207552, 13576234645760, 13576234711296]) 414315828 (.lf [13576301064320, 13576301129856, 13576310567040, 13576310632576, 13577465110656, 13577484247296, 13577564923008, 13577564988544]))) 414354690 (.nd (.lf [13577574491264, 13577603032320, 13577603097856, 13577612536064, 13577612601600, 13577678958720, 13577679024256, 13577688461440]) 414358170 (.nd (.lf [13577688526976, 13658171778176, 13659449828480, 13659549639808, 13659549705344, 13659564647424, 13660827722880, 13660846859520]) 416898423 (.lf [13660927534208, 13660927599744, 13660937102464, 13660942541824, 13661649839360, 13662224753920, 13662324565248, 13662324630784]))))))

def L29 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [13663602649344, 13663621785856, 13663702461696, 13663702527232, 13663712029952, 13664424765696, 13664999680256, 13665099492608]) 417025743 (.lf [13665099558144, 13666377574656, 13666477387008, 13666477452544, 13666486954240, 13666496358656, 13666496424192, 13666497145856])) 417068396 (.nd (.lf [13666497210368, 13672535109760, 13672644359296, 13672644424832, 13672653927552, 13672663397504, 13672663463040, 13672664183808]) 417256599 (.nd (.lf [13672664249344, 13672672900224, 13672672965760, 13672673686528, 13672673752064, 13673913004160, 13674022253696, 13674022319232]) 417298334 (.lf [13674031821952, 13674041291904, 13674041357440, 13674042078208, 13674042143744, 13674050794624, 13674050860160, 13674051580928])))) 417298939 (.nd (.nd (.lf [13674051646464, 13675290898560, 13675310035200, 13675400148096, 13675400213632, 13675409716352, 13675438322944, 13675438388480]) 417341547 (.nd (.lf [13675447826688, 13675447892224, 13675514179712, 13675514245248, 13675523682432, 13675523747968, 13676668788864, 13676687925504]) 417382142 (.lf [13676778038400, 13676778103936, 13676787606656, 13676816213248, 13676816278784, 13676825716992, 13676825782528, 13676892074112]))) 417385624 (.nd (.lf [13676892139648, 13676901576832, 13676901642368, 13760159884544, 13761428432128, 13761537680640, 13761537746176, 13761543250944]) 420007517 (.nd (.lf [13762806327552, 13762825464064, 13762915577088, 13762915642624, 13762921147392, 13762925145344, 13764203358464, 13764312608000]) 420053487 (.lf [13764312673536, 13765006338304, 13765581252864, 13765600389888, 13765690502400, 13765690567936, 13765700069632, 13766978284288]))))) 420138169 (.nd (.nd (.nd (.lf [13767087532288, 13767087598080, 13767781263616, 13768356178688, 13768465426688, 13768465492480, 13768474995200, 13768484464896]) 420180802 (.lf [13768484530688, 13768485251072, 13768485316608, 13770423022336, 13770532272384, 13770532338176, 13770541840896, 13770551310592])) 420243877 (.nd (.lf [13770551376384, 13770552096768, 13770552162304, 13770560813312, 13770560879104, 13770561599488, 13770561665024, 13771800916736]) 420285344 (.nd (.lf [13771910166784, 13771910232576, 13771919735296, 13771929204992, 13771929270784, 13771929991168, 13771930056704, 13771938707712]) 420286217 (.lf [13771938773504, 13771939493888, 13771939559424, 13775901044992, 13776000857344, 13776000922880, 13776010425600, 13776019830016])))) 420410763 (.nd (.nd (.lf [13776019895552, 13776020616192, 13776020681728, 13776029333760, 13776029399296, 13776030120960, 13776030186496, 13777278935296]) 420452232 (.nd (.lf [13777378747648, 13777378813184, 13777388315904, 13777397720320, 13777397785856, 13777398506496, 13777398572032, 13777407224064]) 420453103 (.lf [13777407289600, 13777408011264, 13777408076800, 13778656829696, 13778675966208, 13778756642048, 13778756707584, 13778766210304]))) 420495445 (.nd (.lf [13778794752256, 13778794817792, 13778804254976, 13778804320512, 13778870677760, 13778870743296, 13778880176384, 13778880241920]) 420533286 (.nd (.lf [13780034724096, 13780053860608, 13780134536448, 13780134601984, 13780144104704, 13780172646656, 13780172712192, 13780182149376]) 420537787 (.lf [13780182214912, 13780248572160, 13780248637696, 13780258070784, 13780258136320, 13860741391616, 13862019441920, 13862119253248])))))) 423038309 (.nd (.nd (.nd (.nd (.lf [13862119318784, 13862134260736, 13863397337344, 13863416473856, 13863497149696, 13863497215232, 13863506717952, 13863512157184]) 423102400 (.lf [13864219453696, 13864794368256, 13864894180608, 13864894246144, 13866172262656, 13866191399680, 13866272075008, 13866272140544])) 423165333 (.nd (.lf [13866281642240, 13866994379008, 13867569294080, 13867669104896, 13867669170688, 13868947188480, 13869046999296, 13869047065088]) 423250017 (.nd (.lf [13869056567808, 13869065971968, 13869066037760, 13869066758144, 13869066823680, 13869636137728, 13869735950592, 13869736016384]) 423271042 (.lf [13869745519104, 13869754923264, 13869754989056, 13869755709440, 13869755774976, 13869764425984, 13869764491776, 13869765212160])))) 423271645 (.nd (.nd (.lf [13869765277696, 13871014032128, 13871113844992, 13871113910784, 13871123413504, 13871132817664, 13871132883456, 13871133603840]) 423313405 (.nd (.lf [13871133669376, 13871142320384, 13871142386176, 13871143106560, 13871143172096, 13875104723200, 13875213972736, 13875214038272]) 423438218 (.lf [13875223540992, 13875233010944, 13875233076480, 13875233797120, 13875233862656, 13875242514688, 13875242580224, 13875243301888]))) 423438823 (.nd (.lf [13875243367424, 13876482613504, 13876591863040, 13876591928576, 13876601431296, 13876610901248, 13876610966784, 13876611687424]) 423480583 (.nd (.lf [13876611752960, 13876620404992, 13876620470528, 13876621192192, 13876621257728, 13877860507904, 13877879644416, 13877969757440]) 423522028 (.lf [13877969822976, 13877979325696, 13878007933184, 13878007998720, 13878017435904, 13878017501440, 13878083793152, 13878083858688]))))) 423525796 (.nd (.nd (.nd (.lf [13878093291776, 13878093357312, 13879238402304, 13879257538816, 13879347651840, 13879347717376, 13879357220096, 13879385827584]) 423565243 (.lf [13879385893120, 13879395330304, 13879395395840, 13879461687552, 13879461753088, 13879471186176, 13879471251712, 13959954572544])) 426062717 (.nd (.lf [13961223120128, 13961332368640, 13961332434176, 13961337938944, 13962601015552, 13962620152064, 13962710265088, 13962710330624]) 426108271 (.nd (.lf [13962715835392, 13962719833344, 13963998046464, 13964107296000, 13964107361536, 13964801026304, 13965375940864, 13965395077888]) 426192785 (.lf [13965485190400, 13965485255936, 13965494757632, 13966772972288, 13966882220288, 13966882286080, 13967575951616, 13968150866688])))) 426277469 (.nd (.nd (.lf [13968260114688, 13968260180480, 13968269683200, 13968279152896, 13968279218688, 13968279939072, 13968280004608, 13970217710336]) 426340544 (.nd (.lf [13970326960384, 13970327026176, 13970336528896, 13970345998592, 13970346064384, 13970346784768, 13970346850304, 13970355501312]) 426341417 (.lf [13970355567104, 13970356287488, 13970356353024, 13971595604736, 13971704854784, 13971704920576, 13971714423296, 13971723892992]))) 426383177 (.nd (.lf [13971723958784, 13971724679168, 13971724744704, 13971733395712, 13971733461504, 13971734181888, 13971734247424, 13975695732992]) 426507432 (.nd (.lf [13975795545344, 13975795610880, 13975805113600, 13975814518016, 13975814583552, 13975815304192, 13975815369728, 13975824021760]) 426508303 (.lf [13975824087296, 13975824808960, 13975824874496, 13977073623296, 13977173435648, 13977173501184, 13977183003904, 13977192408320]))))))

def L30 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [13977192473856, 13977193194496, 13977193260032, 13977201912064, 13977201977600, 13977202699264, 13977202764800, 13978451517696]) 426589070 (.lf [13978470654208, 13978551330048, 13978551395584, 13978560898304, 13978589440256, 13978589505792, 13978598942976, 13978599008512])) 426595012 (.nd (.lf [13978665365760, 13978665431296, 13978674864384, 13978674929920, 13979829412096, 13979848548608, 13979929224448, 13979929289984]) 426633874 (.nd (.lf [13979938792704, 13979967334656, 13979967400192, 13979976837376, 13979976902912, 13980043260160, 13980043325696, 13980052758784]) 426637354 (.lf [13980052824320, 14060536079616, 14061814129920, 14061913941248, 14061914006784, 14061928948736, 14063192025344, 14063211161856])))) 429177607 (.nd (.nd (.lf [14063291837696, 14063291903232, 14063301405952, 14063306845184, 14064014141696, 14064589056256, 14064688868608, 14064688934144]) 429259245 (.nd (.lf [14065966950656, 14065986087680, 14066066763008, 14066066828544, 14066076330240, 14066789067008, 14067363982080, 14067463792896]) 429304927 (.lf [14067463858688, 14068741876480, 14068841687296, 14068841753088, 14068851255808, 14068860659968, 14068860725760, 14068861446144]))) 429347580 (.nd (.lf [14068861511680, 14069430825728, 14069530638592, 14069530704384, 14069540207104, 14069549611264, 14069549677056, 14069550397440]) 429368605 (.nd (.lf [14069550462976, 14069559113984, 14069559179776, 14069559900160, 14069559965696, 14070808720128, 14070908532992, 14070908598784]) 429410342 (.lf [14070918101504, 14070927505664, 14070927571456, 14070928291840, 14070928357376, 14070937008384, 14070937074176, 14070937794560]))))) 429410945 (.nd (.nd (.nd (.lf [14070937860096, 14074899411200, 14075008660736, 14075008726272, 14075018228992, 14075027698944, 14075027764480, 14075028485120]) 429535783 (.lf [14075028550656, 14075037202688, 14075037268224, 14075037989888, 14075038055424, 14076277301504, 14076386551040, 14076386616576])) 429577518 (.nd (.lf [14076396119296, 14076405589248, 14076405654784, 14076406375424, 14076406440960, 14076415092992, 14076415158528, 14076415880192]) 429578123 (.nd (.lf [14076415945728, 14077655195904, 14077674332416, 14077764445440, 14077764510976, 14077774013696, 14077802621184, 14077802686720]) 429620731 (.lf [14077812123904, 14077812189440, 14077878481152, 14077878546688, 14077887979776, 14077888045312, 14079033090304, 14079052226816])))) 429661326 (.nd (.nd (.lf [14079142339840, 14079142405376, 14079151908096, 14079180515584, 14079180581120, 14079190018304, 14079190083840, 14079256375552]) 429664808 (.nd (.lf [14079256441088, 14079265874176, 14079265939712, 14152807858688, 14154185753088, 14154200007168, 14154200072704, 14162524196096]) 432244651 (.lf [14163792742656, 14163901992192, 14163902057728, 14163907562496, 14165170637056, 14165189774080, 14165279886592, 14165279952128]))) 432290205 (.nd (.lf [14165285456896, 14165289453824, 14166567668480, 14166676916480, 14166676982272, 14167285221888, 14167285287424, 14167294724608]) 432351525 (.nd (.lf [14167294790144, 14167294888448, 14167370647808, 14167945562880, 14167964699136, 14167978953216, 14168054810880, 14168054876672]) 432375011 (.lf [14168064379392, 14168672684544, 14168672782848, 14170012406528, 14170031542784, 14170045796864, 14170045862400, 14170055299584])))))) 432435771 (.nd (.nd (.nd (.nd (.lf [14170055365120, 14170121656576, 14170121722368, 14170131225088, 14171390300928, 14171409437184, 14171423691264, 14171423756800]) 432477819 (.lf [14171433193984, 14171433259520, 14171499550976, 14171499616768, 14171509119488, 14172226671104, 14172226736640, 14172236173824])) 432502326 (.nd (.lf [14172236239360, 14172787331584, 14172801585664, 14172801651200, 14172811088384, 14172811153920, 14172896582144, 14172896647680]) 432522483 (.nd (.lf [14172896745984, 14172896811520, 14172906150400, 14172906248704, 14172906314240, 14173604565504, 14173604631040, 14173614068224]) 432544376 (.lf [14173614133760, 14174165225984, 14174179480064, 14174179545600, 14174188982784, 14174189048320, 14174274476544, 14174274542080])))) 432564533 (.nd (.nd (.lf [14174274640384, 14174274705920, 14174284044800, 14174284143104, 14174284208640, 14178265358592, 14178365170944, 14178365236480]) 432689658 (.nd (.lf [14178374740224, 14178384144640, 14178384210176, 14178384931840, 14178384996352, 14178393647360, 14178393712896, 14178394434560]) 432690261 (.lf [14178394499072, 14179643252992, 14179743065344, 14179743130880, 14179752634624, 14179762039040, 14179762104576, 14179762826240]))) 432732021 (.nd (.lf [14179762890752, 14179771541760, 14179771607296, 14179772328960, 14179772393472, 14181021147392, 14181040284416, 14181120959744]) 432773468 (.nd (.lf [14181121025280, 14181130529024, 14181159069952, 14181159135744, 14181168572672, 14181168638464, 14181182828800, 14181182894592]) 432775644 (.lf [14181192331520, 14181192397312, 14181234991360, 14181235056896, 14181244494080, 14181244559616, 14182399041792, 14182418178816]))))) 432815516 (.nd (.nd (.nd (.lf [14182498854144, 14182498919680, 14182508423424, 14182536964352, 14182537030144, 14182546467072, 14182546532864, 14182560723200]) 432817406 (.lf [14182560788992, 14182570225920, 14182570291712, 14182612885760, 14182612951296, 14182622388480, 14182622454016, 14253398868480])) 435021263 (.nd (.lf [14254776762880, 14254781514240, 14254781579776, 14263105703168, 14264383752448, 14264483564800, 14264483630336, 14264498572288]) 435356495 (.nd (.lf [14265761646848, 14265780783872, 14265861459200, 14265861524736, 14265871026432, 14265876466688, 14266498402816, 14266498468352]) 435379269 (.lf [14266507905536, 14266507971072, 14266508003840, 14266583763200, 14267158678272, 14267258489088, 14267258554880, 14267885865472])))) 435421322 (.nd (.nd (.lf [14267885898240, 14268536572672, 14268555708928, 14268560460288, 14268636383488, 14268636449280, 14268645952000, 14269225521920]) 435462788 (.nd (.lf [14269244658176, 14269249409536, 14269249475072, 14269258912256, 14269258977792, 14269325334784, 14269325400576, 14269334903296]) 435504254 (.lf [14270603416320, 14270622552576, 14270627303936, 14270627369472, 14270636806656, 14270636872192, 14270703229184, 14270703294976]))) 435507592 (.nd (.lf [14270712797696, 14272000446976, 14272005198336, 14272005263872, 14272014701056, 14272014766592, 14272100260352, 14272100325888]) 435549937 (.nd (.lf [14272100358656, 14272100424192, 14272109828608, 14272109861376, 14272109926912, 14272808178176, 14272808243712, 14272817680896]) 435571830 (.lf [14272817746432, 14273378341376, 14273383092736, 14273383158272, 14273392595456, 14273392660992, 14273478154752, 14273478220288]))))))

def L31 : BT :=
  .nd (.nd (.nd (.nd (.nd (.lf [14273478253056, 14273478318592, 14273487723008, 14273487755776, 14273487821312, 14274186072576, 14274186138112, 14274195575296]) 435613880 (.lf [14274195640832, 14277469036800, 14277578286336, 14277578351872, 14277587855616, 14277597325568, 14277597391104, 14277598112768])) 435717717 (.nd (.lf [14277598177280, 14277606828288, 14277606893824, 14277607615488, 14277607680000, 14278846931200, 14278956180736, 14278956246272]) 435759452 (.nd (.lf [14278965750016, 14278975219968, 14278975285504, 14278976007168, 14278976071680, 14278984722688, 14278984788224, 14278985509888]) 435760057 (.lf [14278985574400, 14280224825600, 14280243962624, 14280334075136, 14280334140672, 14280343644416, 14280372250880, 14280372316672])))) 435802665 (.nd (.nd (.lf [14280381753600, 14280381819392, 14280386507008, 14280386572800, 14280396009728, 14280396075520, 14280448106752, 14280448172288]) 435804980 (.nd (.lf [14280457609472, 14280457675008, 14281602720000, 14281621857024, 14281711969536, 14281712035072, 14281721538816, 14281750145280]) 435844427 (.lf [14281750211072, 14281759648000, 14281759713792, 14281764401408, 14281764467200, 14281773904128, 14281773969920, 14281826001152]))) 435846742 (.nd (.lf [14281826066688, 14281835503872, 14281835569408, 14352602546688, 14353980441088, 14353994695168, 14353994760704, 14362318884096]) 438341901 (.nd (.lf [14363587430656, 14363696680192, 14363696745728, 14363702250496, 14364965325056, 14364984462080, 14365074574592, 14365074640128]) 438387455 (.lf [14365080144896, 14365084141824, 14366362356480, 14366471604480, 14366471670272, 14367079909888, 14367079975424, 14367089412608]))))) 438448775 (.nd (.nd (.nd (.lf [14367089478144, 14367089576448, 14367165335808, 14367740250880, 14367759387136, 14367773641216, 14367849498880, 14367849564672]) 438472261 (.lf [14367859067392, 14368467372544, 14368467470848, 14369807094528, 14369826230784, 14369840484864, 14369840550400, 14369849987584])) 438533021 (.nd (.lf [14369850053120, 14369916344576, 14369916410368, 14369925913088, 14371184988928, 14371204125184, 14371218379264, 14371218444800]) 438575069 (.nd (.lf [14371227881984, 14371227947520, 14371294238976, 14371294304768, 14371303807488, 14372021359104, 14372021424640, 14372030861824]) 438599576 (.lf [14372030927360, 14372582019584, 14372596273664, 14372596339200, 14372605776384, 14372605841920, 14372691270144, 14372691335680])))) 438619733 (.nd (.nd (.lf [14372691433984, 14372691499520, 14372700838400, 14372700936704, 14372701002240, 14373399253504, 14373399319040, 14373408756224]) 438641626 (.nd (.lf [14373408821760, 14373959913984, 14373974168064, 14373974233600, 14373983670784, 14373983736320, 14374069164544, 14374069230080]) 438661783 (.lf [14374069328384, 14374069393920, 14374078732800, 14374078831104, 14374078896640, 14378060046592, 14378159858944, 14378159924480]))) 438786908 (.nd (.lf [14378169428224, 14378178832640, 14378178898176, 14378179619840, 14378179684352, 14378188335360, 14378188400896, 14378189122560]) 438787511 (.nd (.lf [14378189187072, 14379437940992, 14379537753344, 14379537818880, 14379547322624, 14379556727040, 14379556792576, 14379557514240]) 438829271 (.lf [14379557578752, 14379566229760, 14379566295296, 14379567016960, 14379567081472, 14380815835392, 14380834972416, 14380915647744])))))) 438870718 (.nd (.nd (.nd (.nd (.lf [14380915713280, 14380925217024, 14380953757952, 14380953823744, 14380963260672, 14380963326464, 14380977516800, 14380977582592]) 438872894 (.lf [14380987019520, 14380987085312, 14381029679360, 14381029744896, 14381039182080, 14381039247616, 14382193729792, 14382212866816])) 438912766 (.nd (.lf [14382293542144, 14382293607680, 14382303111424, 14382331652352, 14382331718144, 14382341155072, 14382341220864, 14382355411200]) 438914656 (.nd (.lf [14382355476992, 14382364913920, 14382364979712, 14382407573760, 14382407639296, 14382417076480, 14382417142016, 14453193556480]) 441118513 (.lf [14454571450880, 14454576202240, 14454576267776, 14462900391168, 14464178440448, 14464278252800, 14464278318336, 14464293260288])))) 441453745 (.nd (.nd (.lf [14465556334848, 14465575471872, 14465656147200, 14465656212736, 14465665714432, 14465671154688, 14466293090816, 14466293156352]) 441476519 (.nd (.lf [14466302593536, 14466302659072, 14466302691840, 14466378451200, 14466953366272, 14467053177088, 14467053242880, 14467680553472]) 441518572 (.lf [14467680586240, 14468331260672, 14468350396928, 14468355148288, 14468431071488, 14468431137280, 14468440640000, 14469020209920]))) 441560038 (.nd (.lf [14469039346176, 14469044097536, 14469044163072, 14469053600256, 14469053665792, 14469120022784, 14469120088576, 14469129591296]) 441601504 (.nd (.lf [14470398104320, 14470417240576, 14470421991936, 14470422057472, 14470431494656, 14470431560192, 14470497917184, 14470497982976]) 441604842 (.lf [14470507485696, 14471795134976, 14471799886336, 14471799951872, 14471809389056, 14471809454592, 14471894948352, 14471895013888]))))) 441647187 (.nd (.nd (.nd (.lf [14471895046656, 14471895112192, 14471904516608, 14471904549376, 14471904614912, 14472602866176, 14472602931712, 14472612368896]) 441669080 (.lf [14472612434432, 14473173029376, 14473177780736, 14473177846272, 14473187283456, 14473187348992, 14473272842752, 14473272908288])) 441689237 (.nd (.lf [14473272941056, 14473273006592, 14473282411008, 14473282443776, 14473282509312, 14473980760576, 14473980826112, 14473990263296]) 441711130 (.nd (.lf [14473990328832, 14477263724800, 14477372974336, 14477373039872, 14477382543616, 14477392013568, 14477392079104, 14477392800768]) 441814967 (.lf [14477392865280, 14477401516288, 14477401581824, 14477402303488, 14477402368000, 14478641619200, 14478750868736, 14478750934272])))) 441856702 (.nd (.nd (.lf [14478760438016, 14478769907968, 14478769973504, 14478770695168, 14478770759680, 14478779410688, 14478779476224, 14478780197888]) 441857307 (.nd (.lf [14478780262400, 14480019513600, 14480038650624, 14480128763136, 14480128828672, 14480138332416, 14480166938880, 14480167004672]) 441899915 (.lf [14480176441600, 14480176507392, 14480181195008, 14480181260800, 14480190697728, 14480190763520, 14480242794752, 14480242860288]))) 441902230 (.nd (.lf [14480252297472, 14480252363008, 14481397408000, 14481416545024, 14481506657536, 14481506723072, 14481516226816, 14481544833280]) 441941677 (.nd (.lf [14481544899072, 14481554336000, 14481554401792, 14481559089408, 14481559155200, 14481568592128, 14481568657920, 14481620689152]) 441943992 (.lf [14481620754688, 14481630191872, 14481630257408]))))))

def L : BT := (.nd (.nd (.nd (.nd (.nd L0 1626954 L1) 3005531 (.nd L2 171082174 L3)) 177516262 (.nd (.nd L4 186833679 L5) 199511456 (.nd L6 223752708 L7))) 232902057 (.nd (.nd (.nd L8 236347261 L9) 254405559 (.nd L10 262962444 L11)) 270097023 (.nd (.nd L12 281616266 L13) 288131406 (.nd L14 291246600 L15)))) 297301965 (.nd (.nd (.nd (.nd L16 300773672 L17) 334076392 (.nd L18 337209111 L19)) 345338388 (.nd (.nd L20 346853649 L21) 354757882 (.nd L22 359134291 L23))) 361697723 (.nd (.nd (.nd L24 364368190 L25) 367443251 (.nd L26 386727689 L27)) 402078986 (.nd (.nd L28 416980061 L29) 426550063 (.nd L30 435591987 L31)))))

def RingG : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

theorem hg : gchk 145 4 15 72 5 L = true := by
  decide +kernel

def H1 : List ℕ := [25, 4, 6, 1313, 695430, 1897, 780114, 2481, 864798, 3065, 23, 1, 7132, 4233, 1118850, 698472, 1203534, 783156, 1288218, 867840, 1372902, 6399, 47, 23, 1542270, 1121892, 1626954, 1206576, 1711638, 1291260, 1796322, 1375944, 1881006, 9903, 1965690, 47, 2050374, 1629996, 2135058, 1714680, 2219742, 1799364, 2304426, 1884048, 2389110, 1968732, 2473794, 2029056, 2558478, 2138100, 2643162, 2222784, 2727846, 2307468, 2812530, 2392152, 2897214, 2476836, 2981898, 2537160, 17957, 2646204, 18541, 2730888, 19125, 2815572, 19709, 2900256, 20293, 2984940, 20877, 3045264]

def H2 : List ℕ := [1, 6, 4358, 1457, 716599, 2041, 801283, 2625, 885967, 3209, 6691, 23, 25, 4, 1140019, 719353, 1224703, 804037, 1309387, 888721, 1394071, 6713, 10195, 47, 1563439, 1142773, 1648123, 1227457, 1732807, 1312141, 1817491, 1396825, 1902175, 10217, 1986859, 10345, 2071543, 1650877, 2156227, 1735561, 2240911, 1820245, 2325595, 1904929, 2410279, 1989613, 2494963, 2008177, 2579647, 2158981, 2664331, 2243665, 2749015, 2328349, 2833699, 2413033, 2918383, 2497717, 3003067, 2516281, 18101, 2667085, 18685, 2751769, 19269, 2836453, 19853, 2921137, 20437, 3005821, 21021, 3024385]

theorem hax : axChk 145 4 15 L (RingG 6 12) 0 1 1 4 H1 H2 = true := by
  decide +kernel

theorem c0 : chunk 145 15 4 12 L 0 5 = true := by
  decide +kernel

theorem c1 : chunk 145 15 4 12 L 1 5 = true := by
  decide +kernel

theorem c2 : chunk 145 15 4 12 L 2 5 = true := by
  decide +kernel

theorem c3 : chunk 145 15 4 12 L 3 5 = true := by
  decide +kernel

theorem c4 : chunk 145 15 4 12 L 4 5 = true := by
  decide +kernel

theorem c5 : chunk 145 15 4 12 L 5 5 = true := by
  decide +kernel

theorem c6 : chunk 145 15 4 12 L 6 5 = true := by
  decide +kernel

theorem c7 : chunk 145 15 4 12 L 7 5 = true := by
  decide +kernel

theorem c8 : chunk 145 15 4 12 L 8 5 = true := by
  decide +kernel

theorem c9 : chunk 145 15 4 12 L 9 5 = true := by
  decide +kernel

theorem c10 : chunk 145 15 4 12 L 10 5 = true := by
  decide +kernel

theorem c11 : chunk 145 15 4 12 L 11 5 = true := by
  decide +kernel

theorem c12 : chunk 145 15 4 12 L 12 5 = true := by
  decide +kernel

theorem c13 : chunk 145 15 4 12 L 13 5 = true := by
  decide +kernel

theorem c14 : chunk 145 15 4 12 L 14 5 = true := by
  decide +kernel

theorem hch : ∀ j < 15, chunk 145 15 4 12 L j 5 = true := by
  intro j hj
  match j, hj with
  | 0, _ => exact c0
  | 1, _ => exact c1
  | 2, _ => exact c2
  | 3, _ => exact c3
  | 4, _ => exact c4
  | 5, _ => exact c5
  | 6, _ => exact c6
  | 7, _ => exact c7
  | 8, _ => exact c8
  | 9, _ => exact c9
  | 10, _ => exact c10
  | 11, _ => exact c11
  | 12, _ => exact c12
  | 13, _ => exact c13
  | 14, _ => exact c14
  | j + 15, h => exact absurd h (by omega)

end

namespace W

def RingL : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def neg (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

def litTrue (A : ℕ → Bool) (l : ℕ) : Bool := if l % 2 = 0 then A (l / 2) else !A (l / 2)

def clauseSat (A : ℕ → Bool) (c : List ℕ) : Bool := c.any (litTrue A)

def has : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => Nat.beq x y || has xs y

def nth : List (List ℕ) → ℕ → Option (List ℕ)
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, i + 1 => nth cs i

def get (O L : List (List ℕ)) (h : ℕ) : Option (List ℕ) :=
  if h % 2 = 0 then nth O (h / 2) else nth L (h / 2)

def unk (f : List ℕ) (c : List ℕ) : List ℕ := c.filter (fun l => !has f l)

def rup (O L : List (List ℕ)) : List ℕ → List ℕ → Bool
  | [], _ => false
  | h :: hs, f =>
    match get O L h with
    | none => false
    | some c =>
      match unk f c with
      | [] => true
      | [l] => rup O L hs (neg l :: f)
      | _ => false

def chk (O : List (List ℕ)) : List (List ℕ) → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | L, s :: ss => rup O L s.2 s.1 && chk O (s.1 :: L) ss

def addAll : List (List ℕ) → List (List ℕ × List ℕ) → List (List ℕ)
  | L, [] => L
  | L, s :: ss => addAll (s.1 :: L) ss

theorem litTrue_neg (A : ℕ → Bool) (l : ℕ) : litTrue A (neg l) = !litTrue A l := by
  unfold litTrue neg
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

theorem has_mem : ∀ (f : List ℕ) (y : ℕ), has f y = true → y ∈ f := by
  intro f y
  induction f with
  | nil => simp [has]
  | cons x xs ih =>
    intro h
    simp only [has, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem nth_mem : ∀ (db : List (List ℕ)) (i : ℕ) (c : List ℕ), nth db i = some c → c ∈ db := by
  intro db
  induction db with
  | nil => intro i c h; simp [nth] at h
  | cons d ds ih =>
    intro i c h
    cases i with
    | zero => simp [nth] at h; subst h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih i c h)

theorem get_mem (O L : List (List ℕ)) (h : ℕ) (c : List ℕ) (hc : get O L h = some c) : c ∈ O ∨ c ∈ L := by
  unfold get at hc
  split_ifs at hc
  · exact Or.inl (nth_mem _ _ _ hc)
  · exact Or.inr (nth_mem _ _ _ hc)

theorem rup_sound (A : ℕ → Bool) (O L : List (List ℕ)) (hO : ∀ c ∈ O, clauseSat A c = true)
    (hL : ∀ c ∈ L, clauseSat A c = true) :
    ∀ (hs f : List ℕ), (∀ l ∈ f, litTrue A l = false) → rup O L hs f = true → False := by
  intro hs
  induction hs with
  | nil => intro f _ h; simp [rup] at h
  | cons h hs ih =>
    intro f hf hr
    unfold rup at hr
    split at hr
    · simp at hr
    · rename_i c hc
      have hsat : clauseSat A c = true := by
        rcases get_mem O L h c hc with h' | h'
        · exact hO c h'
        · exact hL c h'
      unfold clauseSat at hsat
      rw [List.any_eq_true] at hsat
      obtain ⟨l0, hl0, hA⟩ := hsat
      have hin : l0 ∈ unk f c := by
        unfold unk
        rw [List.mem_filter]
        refine ⟨hl0, ?_⟩
        cases hh : has f l0
        · rfl
        · have := hf l0 (has_mem f l0 hh)
          rw [this] at hA; exact absurd hA (by simp)
      split at hr
      · rename_i heq; rw [heq] at hin; simp at hin
      · rename_i l heq
        rw [heq] at hin
        simp at hin
        subst hin
        apply ih (neg l0 :: f) _ hr
        intro l hl
        rcases List.mem_cons.1 hl with hl | hl
        · subst hl; rw [litTrue_neg, hA]; rfl
        · exact hf l hl
      · simp at hr

theorem lemma_sat (A : ℕ → Bool) (O L : List (List ℕ)) (hO : ∀ c ∈ O, clauseSat A c = true)
    (hL : ∀ c ∈ L, clauseSat A c = true) (hs C : List ℕ) (h : rup O L hs C = true) :
    clauseSat A C = true := by
  by_contra hc
  apply rup_sound A O L hO hL hs C _ h
  intro l hl
  unfold clauseSat at hc
  rw [List.any_eq_true] at hc
  cases hA : litTrue A l
  · rfl
  · exact absurd ⟨l, hl, hA⟩ hc

theorem chk_sound (A : ℕ → Bool) (O : List (List ℕ)) (hO : ∀ c ∈ O, clauseSat A c = true) :
    ∀ (L : List (List ℕ)) (ss : List (List ℕ × List ℕ)),
    chk O L ss = true → (∀ c ∈ L, clauseSat A c = true) → ∀ c ∈ addAll L ss, clauseSat A c = true := by
  intro L ss
  induction ss generalizing L with
  | nil => intro _ h; simpa [addAll] using h
  | cons s ss ih =>
    intro hc hL
    simp only [chk, Bool.and_eq_true] at hc
    have hs := lemma_sat A O L hO hL s.2 s.1 hc.1
    apply ih (s.1 :: L) hc.2
    intro c hcm
    rcases List.mem_cons.1 hcm with h | h
    · subst h; exact hs
    · exact hL c h

def cnf (N : List (List ℕ)) (s t : ℕ) : List (List ℕ) :=
  [2 * s] :: [2 * t + 1] ::
    ((List.range N.length).map (fun w => (2 * w + 1) :: (N.getD w []).map (fun y => 2 * y)) ++
      (List.range N.length).map (fun w => 2 * w :: (N.getD w []).map (fun y => 2 * y + 1)))

def Avoid (N : List (List ℕ)) (p : ℕ → ℕ) (v : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, r 0 = v ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧ ∀ i j, r i ≠ p j

noncomputable def Asg (N : List (List ℕ)) (p : ℕ → ℕ) (v : ℕ) : Bool :=
  !(@decide (Avoid N p v) (Classical.propDecidable _))

theorem asg_false (N : List (List ℕ)) (p : ℕ → ℕ) (v : ℕ) : Asg N p v = false ↔ Avoid N p v := by
  unfold Asg; simp

theorem lit_pos (A : ℕ → Bool) (y : ℕ) : litTrue A (2 * y) = A y := by
  unfold litTrue
  split
  · rw [show 2 * y / 2 = y by omega]
  · omega

theorem lit_neg (A : ℕ → Bool) (y : ℕ) : litTrue A (2 * y + 1) = !A y := by
  unfold litTrue
  split
  · omega
  · rw [show (2 * y + 1) / 2 = y by omega]

theorem avoid_shift (N : List (List ℕ)) (p r : ℕ → ℕ) (hr : ∀ i, r (i + 1) ∈ N.getD (r i) [])
    (hd : ∀ i j, r i ≠ p j) : Avoid N p (r 1) :=
  ⟨fun i => r (i + 1), rfl, fun i => hr (i + 1), fun i j => hd (i + 1) j⟩

theorem cnf_sat (N : List (List ℕ)) (s t : ℕ) (p q : ℕ → ℕ) (hp0 : p 0 = s) (hq0 : q 0 = t)
    (hp : ∀ i, p (i + 1) ∈ N.getD (p i) []) (hq : ∀ i, q (i + 1) ∈ N.getD (q i) [])
    (hd : ∀ i j, p i ≠ q j) (hne : ∀ w < N.length, N.getD w [] ≠ []) :
    ∀ c ∈ cnf N s t, clauseSat (Asg N p) c = true := by
  have npos : ∀ v, (∃ j, p j = v) → Asg N p v = true := by
    rintro v ⟨j, rfl⟩
    cases h : Asg N p (p j)
    · obtain ⟨r, hr0, -, hrd⟩ := (asg_false N p _).1 h
      exact absurd hr0 (hrd 0 j)
    · rfl
  intro c hc
  unfold cnf at hc
  rcases List.mem_cons.1 hc with hc | hc
  · subst hc
    simp only [clauseSat, List.any_cons, List.any_nil, lit_pos, Bool.or_false]
    exact npos s ⟨0, hp0⟩
  rcases List.mem_cons.1 hc with hc | hc
  · subst hc
    simp only [clauseSat, List.any_cons, List.any_nil, lit_neg, Bool.or_false, Bool.not_eq_true']
    rw [asg_false]
    exact ⟨q, hq0, hq, fun i j h => hd j i h.symm⟩
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
    have hwl := List.mem_range.1 hw
    simp only [clauseSat, List.any_cons, List.any_map, lit_neg, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Function.comp_apply, lit_pos]
    by_cases hA : Asg N p w = false
    · exact Or.inl hA
    right
    by_cases hin : ∃ j, p j = w
    · obtain ⟨j, rfl⟩ := hin
      exact ⟨p (j + 1), hp j, npos _ ⟨j + 1, rfl⟩⟩
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hne w hwl)
      refine ⟨y, hy, ?_⟩
      cases hAy : Asg N p y
      · obtain ⟨r, hr0, hrs, hrd⟩ := (asg_false N p y).1 hAy
        apply absurd _ hA
        rw [asg_false]
        refine ⟨fun i => match i with | 0 => w | i + 1 => r i, rfl, ?_, ?_⟩
        · intro i
          cases i with
          | zero => show r 0 ∈ N.getD w []; rw [hr0]; exact hy
          | succ i => exact hrs i
        · intro i j
          cases i with
          | zero => exact fun h => hin ⟨j, h.symm⟩
          | succ i => exact hrd i j
      · rfl
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hc
    simp only [clauseSat, List.any_cons, List.any_map, lit_pos, Bool.or_eq_true,
      List.any_eq_true, Function.comp_apply, lit_neg, Bool.not_eq_true']
    cases hA : Asg N p w
    · right
      obtain ⟨r, hr0, hrs, hrd⟩ := (asg_false N p w).1 hA
      refine ⟨r 1, ?_, (asg_false N p _).2 (avoid_shift N p r hrs hrd)⟩
      have := hrs 0
      rw [hr0] at this
      exact this
    · exact Or.inl rfl

def O0 : List (List ℕ) := [[0],
  [3],
  [1, 2, 24],
  [3, 4],
  [5, 6, 28],
  [7, 8],
  [9, 10, 32],
  [11, 12],
  [13, 14, 36],
  [15, 16],
  [17, 18, 40],
  [19, 20],
  [21, 22, 44],
  [23, 0],
  [25, 26, 48],
  [27, 28, 2],
  [29, 30, 52],
  [31, 32, 6],
  [33, 34, 56],
  [35, 36, 10],
  [37, 38, 60],
  [39, 40, 14],
  [41, 42, 64],
  [43, 44, 18],
  [45, 46, 68],
  [47, 24, 22],
  [49, 50, 72],
  [51, 52, 26],
  [53, 54, 76],
  [55, 56, 30],
  [57, 58, 80],
  [59, 60, 34],
  [61, 62, 84],
  [63, 64, 38],
  [65, 66, 88],
  [67, 68, 42],
  [69, 70, 92],
  [71, 48, 46],
  [73, 74, 96],
  [75, 76, 50],
  [77, 78, 100],
  [79, 80, 54],
  [81, 82, 104],
  [83, 84, 58],
  [85, 86, 108],
  [87, 88, 62],
  [89, 90, 112],
  [91, 92, 66],
  [93, 94, 116],
  [95, 72, 70],
  [97, 98, 120],
  [99, 100, 74],
  [101, 102, 124],
  [103, 104, 78],
  [105, 106, 128],
  [107, 108, 82],
  [109, 110, 132],
  [111, 112, 86],
  [113, 114, 136],
  [115, 116, 90],
  [117, 118, 140],
  [119, 96, 94],
  [121, 122],
  [123, 124, 98],
  [125, 126],
  [127, 128, 102],
  [129, 130],
  [131, 132, 106],
  [133, 134],
  [135, 136, 110],
  [137, 138],
  [139, 140, 114],
  [141, 142],
  [143, 120, 118],
  [0, 3, 25],
  [2, 5],
  [4, 7, 29],
  [6, 9],
  [8, 11, 33],
  [10, 13],
  [12, 15, 37],
  [14, 17],
  [16, 19, 41],
  [18, 21],
  [20, 23, 45],
  [22, 1],
  [24, 27, 49],
  [26, 29, 3],
  [28, 31, 53],
  [30, 33, 7],
  [32, 35, 57],
  [34, 37, 11],
  [36, 39, 61],
  [38, 41, 15],
  [40, 43, 65],
  [42, 45, 19],
  [44, 47, 69],
  [46, 25, 23],
  [48, 51, 73],
  [50, 53, 27],
  [52, 55, 77],
  [54, 57, 31],
  [56, 59, 81],
  [58, 61, 35],
  [60, 63, 85],
  [62, 65, 39],
  [64, 67, 89],
  [66, 69, 43],
  [68, 71, 93],
  [70, 49, 47],
  [72, 75, 97],
  [74, 77, 51],
  [76, 79, 101],
  [78, 81, 55],
  [80, 83, 105],
  [82, 85, 59],
  [84, 87, 109],
  [86, 89, 63],
  [88, 91, 113],
  [90, 93, 67],
  [92, 95, 117],
  [94, 73, 71],
  [96, 99, 121],
  [98, 101, 75],
  [100, 103, 125],
  [102, 105, 79],
  [104, 107, 129],
  [106, 109, 83],
  [108, 111, 133],
  [110, 113, 87],
  [112, 115, 137],
  [114, 117, 91],
  [116, 119, 141],
  [118, 97, 95],
  [120, 123],
  [122, 125, 99],
  [124, 127],
  [126, 129, 103],
  [128, 131],
  [130, 133, 107],
  [132, 135],
  [134, 137, 111],
  [136, 139],
  [138, 141, 115],
  [140, 143],
  [142, 121, 119]]

theorem hO0 : O0 = cnf (RingL 6 12) 0 1 := by
  decide +kernel

theorem hne0 : ∀ w < (RingL 6 12).length, (RingL 6 12).getD w [] ≠ [] := by
  decide +kernel

def WD0 : List (List ℕ) := []

def WS0 : List (List ℕ × List ℕ) := [
    ([42, 67], [0, 2, 70, 170, 4, 194, 192, 190, 168, 166]),
    ([20, 45], [0, 168, 170]),
    ([44, 69], [0, 2, 192, 170, 4, 194]),
    ([8, 33, 56, 60, 64], [156, 36, 158, 38, 160, 40, 162, 42, 164, 44, 166, 46, 3]),
    ([29, 56, 60, 64, 76], [2, 150, 152, 154, 1, 34, 58, 32, 56]),
    ([29, 60, 64, 76, 80], [2, 1, 60, 150, 62, 152, 180, 154, 156, 158, 38, 160, 40, 162, 42, 164, 44, 166, 46, 7]),
    ([14, 39, 64], [0, 162, 42, 44, 170, 164, 46, 168, 166]),
    ([29, 64, 76, 80, 84], [2, 3, 64, 150, 66, 152, 1, 184, 154, 160, 158, 182, 156, 180, 34, 58, 32, 56]),
    ([29, 30, 56, 76], [32, 58, 56]),
    ([15, 29, 56, 76], [2, 1, 150, 152, 154, 34, 156, 36, 158, 38, 160]),
    ([10, 15, 39, 59], [158, 160, 184, 62, 38]),
    ([15, 29, 39, 76, 80], [2, 3, 60, 150, 1, 152, 154, 156, 180, 182, 62, 184]),
    ([18, 43], [166, 46, 21]),
    ([29, 76, 80, 84, 88], [11, 68, 25, 1, 188, 164, 162, 3, 186]),
    ([11, 30, 33], [156, 178, 154]),
    ([15, 30, 39, 57, 59], [9, 1, 180, 62, 182, 184]),
    ([40, 65, 88], [188, 68, 31]),
    ([15, 30, 57, 59, 84, 88], [3, 186, 1, 66, 64, 62, 40, 180, 38, 5]),
    ([11, 14, 30, 57], [7, 14, 16, 180, 182]),
    ([16, 65, 88], [5, 68, 164, 37, 13]),
    ([76, 80, 84, 88, 94], [0, 2, 13, 170, 4, 30, 194, 28, 218, 242, 52, 54, 176, 56, 58, 60, 5, 3, 162, 1, 27, 66, 64, 62, 40, 38]),
    ([10, 14, 55, 80, 84, 88], [162, 3, 29, 66, 64, 40, 38, 62, 60, 58, 36, 34, 12, 10]),
    ([10, 34, 55, 56], [36, 58, 34, 12, 10]),
    ([10, 55, 80, 84, 88], [3, 158, 160, 38, 1, 60, 25, 62, 186, 64, 13, 66]),
    ([15, 36, 61, 84, 88], [184, 64, 186, 66, 15]),
    ([34, 53, 55, 80, 84, 88], [2, 3, 150, 182, 14, 16, 1, 62, 60, 58, 36, 176, 34, 152]),
    ([11, 31, 53], [2, 176, 150, 152, 154, 34, 156]),
    ([80, 84, 88, 94, 100], [13, 80, 82, 7, 200, 1, 25, 3, 58, 180]),
    ([11, 30, 57, 59, 84, 88], [19, 21]),
    ([13, 14, 84, 88], [16, 162, 19, 45, 66, 40, 64]),
    ([26, 52, 94], [0, 2, 54, 170, 4, 194, 28, 218, 52, 242]),
    ([11, 57, 59, 84, 88, 94], [2, 5, 9, 1, 150, 30, 152, 154, 34, 156]),
    ([10, 15, 59, 84, 88], [158, 160, 15, 38, 62]),
    ([84, 88, 94, 100, 104], [11, 84, 86, 204, 3, 1, 162, 27, 53, 66, 64, 62, 40, 38]),
    ([14, 63, 88], [162, 29, 55, 66]),
    ([38, 63, 88], [66, 1, 37, 186]),
    ([11, 15, 35, 39, 57, 59, 94], [2, 41, 180, 150, 19, 156, 11, 154, 30, 152]),
    ([11, 31, 94], [2, 21, 13, 150, 30, 152, 154, 34, 156]),
    ([88, 94, 100, 104, 108], [2, 9, 88, 90, 5, 7, 208, 184, 160, 158, 1, 47, 182, 180, 206, 204, 58, 82, 80, 53, 56, 30, 15]),
    ([30, 52, 94], [2, 32, 17, 30]),
    ([11, 39, 58, 61], [184, 206, 182]),
    ([11, 30, 39, 53, 58, 63, 100, 104], [1, 208, 86, 84, 60, 58, 82, 56, 80]),
    ([11, 15, 39, 63, 94, 100, 104], [9, 5, 1, 53, 58, 56, 204, 82, 80]),
    ([94, 100, 104, 108, 112, 116], [9, 96, 92, 94, 85, 212, 61, 188, 164, 162, 186, 210, 1, 65, 158, 160, 184, 38, 208, 86, 84, 60, 41, 36, 82, 12, 80, 10, 56, 34, 7]),
    ([26, 52, 76, 96], [0, 2, 54, 78, 76, 4, 52, 28]),
    ([39, 54, 80, 95, 96, 100, 112], [0, 2, 82, 80, 170, 4, 56, 194, 1, 30, 67, 77, 162, 42, 51, 164, 92, 65, 166, 89, 87, 94, 85, 216, 218, 98, 196, 76, 78]),
    ([10, 39, 55, 56, 95, 96, 112], [0, 2, 47, 158, 38, 170, 4, 160, 194, 79, 162, 42, 53, 164, 92, 67, 166, 91, 89, 94, 87, 216, 218, 98, 196, 28, 76, 198, 78, 200]),
    ([10, 14, 39, 52, 56, 58, 85, 112], [0, 2, 81, 162, 42, 210, 208, 170, 4, 55, 164, 206, 194, 92, 69, 166, 36, 93, 91, 12, 94, 89, 10, 216, 34, 218, 32, 28, 30]),
    ([10, 39, 52, 56, 58, 85, 87, 112], [0, 2, 1, 158, 170, 4, 160, 194, 184, 38, 208, 36, 210, 90, 12, 212, 92, 10, 94, 34, 32, 30, 28, 218, 216, 91, 214, 93, 190, 166]),
    ([66, 69], [214, 93, 190, 95, 166]),
    ([53, 70, 95], [0, 2, 98, 170, 4, 194, 218, 196, 28, 198]),
    ([12, 39, 66, 71, 85, 87, 112], [3, 216, 94, 92, 90, 33, 208, 160, 184]),
    ([39, 62, 67, 87], [210, 90, 212]),
    ([10, 39, 56, 58, 95, 96, 100, 104, 108, 112], [13, 158, 15, 84, 86, 88, 9, 5, 3, 1, 105, 208, 81, 184, 160, 162, 42, 164]),
    ([12, 39, 67, 85, 87], [3, 107, 208, 83, 184, 160, 162, 42, 164]),
    ([10, 39, 58, 95, 96, 100, 104, 108, 112], [0, 2, 3, 158, 60, 84, 170, 4, 86, 194, 88, 1, 7, 9, 218, 98, 196, 28, 76, 78, 30, 200, 32, 202]),
    ([10, 35, 38, 58], [38, 206, 40]),
    ([34, 70, 95, 96], [0, 2, 13, 98, 76, 170, 4, 150, 194, 218, 196, 28, 78, 30, 200, 152, 32, 202, 34, 36]),
    ([10, 38, 52, 58, 66, 71, 96, 100, 104, 108, 112], [2, 17, 216, 94, 92, 45, 90, 68, 88, 86, 64, 84, 69, 82, 60, 80, 107, 27, 30]),
    ([19, 38, 41], [164, 186, 162])]

def WD1 : List (List ℕ) := addAll WD0 WS0

theorem wc0 : chk O0 WD0 WS0 = true := by
  decide +kernel

def WS1 : List (List ℕ × List ℕ) := [
    ([10, 38, 52, 58, 71, 96, 100, 104, 108, 112], [2, 3, 119, 95, 1, 188, 212, 66, 90, 88, 86, 64, 84, 73, 82, 60, 80, 111, 31, 30]),
    ([10, 38, 53, 58, 67, 100, 104, 108], [9, 121, 97, 3, 188, 212, 66, 90, 88, 86, 84, 71, 82, 56, 80]),
    ([10, 58, 95, 96, 100, 104, 108, 112], [13, 11, 9, 3, 1, 25, 216, 94, 92, 53, 90, 88, 86, 84, 73, 82, 56, 80]),
    ([30, 53, 58, 80, 100], [60, 58, 82, 56, 80]),
    ([38, 87, 88], [57, 90]),
    ([66, 71, 91], [31, 94, 216]),
    ([11, 38, 53, 58, 95, 100, 104, 108, 112], [79, 5, 31, 84, 86, 88, 3, 92, 1, 131, 212, 107, 188, 13]),
    ([52, 56, 60, 64, 76, 96], [2, 45, 125, 30]),
    ([38, 52, 58, 67, 96, 100, 104, 108], [135, 111, 17, 188, 212, 66, 7, 88, 86, 64, 84, 60, 1, 200, 80, 82]),
    ([11, 29, 52], [2, 32, 150, 152, 154, 34, 156]),
    ([38, 58, 95, 96, 100, 104, 108, 112], [0, 2, 15, 7, 3, 170, 4, 1, 194, 30, 51, 28, 200, 80, 218, 82, 9, 84, 92, 86, 11, 88]),
    ([52, 58, 95, 96, 100, 104, 108, 112], [0, 2, 1, 17, 61, 170, 4, 3, 194, 30, 53, 28, 200, 218, 51, 84, 86, 208, 88, 37, 90, 11, 92]),
    ([58, 95, 96, 100, 104, 108, 112], [1, 3, 19, 43, 91, 61, 17, 84, 86, 88, 39, 90, 13, 92]),
    ([15, 39, 53, 59, 95, 96, 100, 112], [125, 93, 115, 204, 55, 58]),
    ([39, 53, 59, 95, 96, 100, 112], [1, 135, 210, 42, 47, 79, 162, 164, 92, 123, 17, 147]),
    ([38, 53, 59, 88, 100, 108], [21, 79, 88, 64, 62, 40, 38, 97, 93, 58, 204, 82, 56, 80]),
    ([53, 59, 95, 96, 100, 108, 112], [3, 51, 1, 92, 21, 212, 151, 188, 127, 33]),
    ([38, 67, 89], [153, 212, 129, 188, 35]),
    ([52, 59, 70, 95, 96, 100], [0, 2, 98, 76, 170, 4, 194, 218, 196, 28, 78, 30, 200, 80, 32, 202, 82, 204]),
    ([38, 71, 89, 112], [3, 27, 92]),
    ([38, 52, 59, 71, 96, 100, 108, 112], [2, 1, 31, 89, 88, 64, 62, 40, 38, 21, 30, 71, 200, 80, 82, 204, 103, 202]),
    ([15, 39, 52, 57, 59, 96], [2, 131, 141, 23, 202, 30, 200, 73]),
    ([14, 39, 88], [95, 151, 210]),
    ([15, 39, 52, 59, 95, 96, 100, 112], [2, 3, 145, 27, 204, 75, 30, 200, 77]),
    ([100, 104, 108, 112, 116, 118], [81, 266, 23, 15, 11, 7, 1, 3, 42, 162, 92, 164, 37, 143, 167]),
    ([39, 52, 54, 59, 81, 112], [0, 2, 204, 170, 4, 202, 194, 139, 32, 5, 162, 42, 30, 92, 164, 28, 145, 218, 169, 39]),
    ([14, 39, 58, 85, 112, 116, 118], [7, 159, 162, 42, 210, 208, 92, 234, 164, 91, 206, 147, 158, 171, 69, 94, 96, 57, 266]),
    ([29, 39, 52, 54, 58, 85, 87, 112], [35, 32, 77, 202]),
    ([39, 58, 67, 85, 87], [67, 71, 208, 158, 95]),
    ([39, 52, 77, 79, 104, 108, 112], [0, 2, 200, 82, 84, 7, 170, 4, 86, 194, 88, 1, 3, 30, 28, 218, 47, 75, 92, 158, 90, 97, 208]),
    ([53, 66, 91, 116], [49, 94, 96, 79]),
    ([15, 39, 58, 61], [101, 184, 158, 160]),
    ([60, 85, 88, 108], [208, 88, 90]),
    ([39, 53, 58, 79, 88, 104, 108], [21, 3, 1, 86, 84, 82, 60, 139, 58, 133]),
    ([39, 53, 58, 79, 104, 108, 112, 116], [1, 92, 7, 212, 187, 210, 188, 163, 234, 164, 11, 162, 86, 84, 82, 60, 58, 135, 143, 158, 38, 160]),
    ([15, 39, 53, 59, 79], [169, 137, 159, 204, 82, 58]),
    ([39, 77, 79, 104, 108, 112, 116], [13, 3, 1, 27, 162, 42, 92, 164, 11, 167, 191]),
    ([38, 53, 89, 112, 116], [39, 13, 92]),
    ([38, 53, 59, 79, 108, 112, 116], [1, 67, 125, 88, 64, 62, 40, 38, 143, 139, 58, 204, 82]),
    ([38, 59, 77, 79, 108, 112, 116], [0, 2, 1, 200, 82, 170, 4, 204, 194, 202, 32, 30, 28, 218, 39, 69, 127, 88, 64, 141, 62, 40, 38]),
    ([52, 79, 104, 108, 112, 116, 118], [0, 2, 31, 170, 4, 224, 194, 7, 200, 1, 82, 84, 86, 88, 71, 41, 45, 92, 218, 94, 28, 96, 30, 266, 61, 85, 87]),
    ([104, 108, 112, 116, 118, 124], [33, 104, 106, 1, 224, 9, 3, 7, 73, 88, 86, 84, 82, 60, 155, 58, 149]),
    ([38, 53, 81, 83, 108, 112, 116], [9, 75, 133, 88, 64, 86, 62, 40, 7, 204, 38, 226, 147, 202]),
    ([15, 39, 53, 59, 81], [185, 153, 175, 204]),
    ([39, 53, 81, 83, 88, 108], [43, 1, 86, 23, 25]),
    ([53, 81, 83, 108, 112, 116], [5, 1, 92, 29, 212, 209, 210, 188, 185, 234, 164, 162, 3, 33, 86]),
    ([39, 52, 58, 83, 108, 112, 116, 118], [0, 2, 86, 88, 39, 170, 4, 35, 29, 194, 27, 92, 81, 94, 218, 96, 28, 266, 98, 30, 76, 196, 37, 78, 200]),
    ([15, 39, 52, 57, 59, 118], [51, 183, 193, 266, 139]),
    ([39, 81, 83, 108, 112, 116, 118], [5, 3, 45, 200, 204, 226, 224, 1, 51, 162, 42, 92, 164, 191, 215, 85, 94, 96, 59, 266]),
    ([38, 52, 57, 89, 112, 116, 118], [0, 2, 59, 63, 92, 170, 4, 94, 194, 96, 218, 266, 98, 196, 28, 76, 78, 30, 200, 32, 202]),
    ([38, 52, 59, 81, 108, 112, 116, 118], [2, 204, 1, 91, 149, 88, 64, 62, 40, 180, 38, 191, 81, 145, 202, 30, 266, 200, 131]),
    ([108, 112, 116, 118, 124, 128], [0, 2, 19, 108, 170, 4, 110, 194, 228, 5, 11, 1, 86, 88, 93, 63, 67, 92, 218, 94, 28, 96, 30, 266, 83, 107, 109]),
    ([38, 52, 85, 87, 112, 116, 118, 124], [0, 2, 95, 5, 65, 92, 170, 4, 69, 94, 194, 96, 218, 266, 98, 196, 28, 109, 76, 78, 30, 200, 85, 111, 67, 230, 204, 104, 228, 82, 106]),
    ([52, 59, 70, 80, 95, 96, 104, 124], [69, 104, 106, 224, 82, 200]),
    ([39, 52, 59, 80, 85, 87, 89, 95, 96, 112, 124], [2, 230, 228, 92, 1, 97, 119, 227, 212, 158, 203, 188, 89, 164, 30, 162, 139, 61, 200, 104, 82, 106]),
    ([39, 52, 59, 85, 87, 89, 95, 112, 118, 124], [92, 266, 1, 59, 226, 204, 200, 224, 15, 73, 162, 42, 99, 164, 229, 205]),
    ([39, 52, 85, 87, 91, 94, 116], [153, 157, 96, 158, 94, 123]),
    ([52, 85, 87, 89, 112, 116, 118, 124], [0, 2, 9, 92, 1, 3, 266, 170, 4, 57, 103, 98, 76, 194, 218, 196, 78, 28, 200, 30, 59]),
    ([52, 85, 87, 112, 116, 118, 124], [2, 1, 11, 90, 71, 208, 53, 215, 21, 230, 204, 97, 228, 30, 175, 266, 69, 147, 104, 200, 106, 82]),
    ([15, 39, 53, 59, 83, 103], [31, 47, 228, 106])]

def WD2 : List (List ℕ) := addAll WD1 WS1

theorem wc1 : chk O0 WD1 WS1 = true := by
  decide +kernel

def WS2 : List (List ℕ × List ℕ) := [
    ([14, 39, 71, 112], [75, 162, 42, 92, 164, 109, 215, 239]),
    ([39, 53, 59, 85, 95, 96, 112, 124], [93, 141, 230, 1, 104, 3]),
    ([39, 53, 85, 87, 95, 96, 112, 116, 124], [1, 67, 63, 143, 3, 92, 61, 90, 208]),
    ([85, 87, 95, 112, 116, 118, 124], [9, 266, 1, 51, 117]),
    ([38, 53, 87, 112, 116], [53, 119]),
    ([53, 85, 87, 89, 94, 112, 116, 124], [1, 92, 69, 73, 141, 145, 249, 212, 230, 158, 208, 225, 188, 175, 184, 164, 182, 162, 177, 11, 59, 58, 104, 80, 56]),
    ([112, 116, 118, 124, 128, 132], [29, 112, 114, 232, 5, 15, 1, 3, 87, 90, 208, 69, 45, 61, 231, 230, 228, 106, 167, 104]),
    ([15, 39, 53, 59, 87, 124, 128], [63, 233, 201, 223, 58, 56, 80, 104, 15, 106, 230, 108, 232, 110]),
    ([15, 53, 55, 56], [58, 203, 211, 158, 38, 160]),
    ([39, 53, 89, 91, 116, 124, 128], [77, 212, 257, 210, 188, 233, 234, 164, 162, 3, 81, 86, 232, 110, 108, 84, 60, 1, 82, 56, 106, 80, 104]),
    ([15, 52, 56, 76, 118], [2, 241, 30, 171, 199, 266]),
    ([15, 52, 58, 84, 87, 118, 124, 128], [86, 232, 110, 108, 84, 60, 1, 200, 82, 106, 80, 104]),
    ([15, 39, 52, 58, 87, 91, 116, 118, 124, 128], [0, 2, 1, 81, 31, 87, 133, 266, 170, 4, 150, 208, 98, 76, 194, 210, 218, 196, 28, 78, 30, 200, 152, 32, 202, 154, 34, 257]),
    ([15, 39, 52, 87, 91, 116, 118, 124, 128], [1, 51, 5, 200, 204, 82, 80, 104, 106, 228, 108, 230, 110, 232]),
    ([15, 39, 89, 91, 116, 118, 124, 128], [0, 2, 9, 1, 170, 4, 234, 194, 210, 212, 137, 94, 218, 96, 28, 266, 30, 153, 129, 38, 158, 160]),
    ([35, 54, 58, 63, 77, 87, 124, 128], [206, 208, 232, 86, 110, 108, 84, 82, 106, 80, 104]),
    ([39, 89, 91, 116, 118, 124, 128], [0, 2, 3, 13, 259, 210, 42, 234, 170, 4, 162, 164, 194, 247, 271, 141, 94, 218, 96, 28, 266, 98, 30, 157, 76, 196, 32, 78, 200, 1, 202, 204, 45, 228, 108, 230, 110, 232]),
    ([118, 124, 128, 132, 136, 140], [0, 2, 120, 21, 116, 170, 4, 118, 236, 194, 1, 119, 93, 143, 94, 218, 96, 28, 266, 98, 30, 159, 76, 196, 135, 32, 161, 38, 78, 40, 200, 202, 204, 47, 228, 108, 230, 110, 232, 64, 234]),
    ([71, 88, 95, 113, 136], [236, 116, 118, 240, 238, 216, 177]),
    ([52, 54, 59, 63, 77, 86, 124, 128, 132, 136], [0, 2, 234, 170, 4, 207, 209, 194, 257, 139, 30, 217, 28, 218, 1, 107, 114, 82, 112, 80, 104, 106, 228, 108, 110]),
    ([54, 77, 82, 108, 124, 128], [110, 108, 84, 82, 106, 80, 104]),
    ([77, 78, 104, 124], [80, 106, 104]),
    ([52, 54, 59, 60, 77, 104, 108, 112, 124], [62, 1, 105, 82, 40, 204, 38, 202, 180, 255]),
    ([52, 54, 59, 60, 77, 84, 86, 88, 112, 124, 128, 132], [62, 114, 112, 1, 5, 228, 115, 204, 40, 202, 38, 229]),
    ([52, 54, 59, 77, 84, 86, 88, 95, 124, 128, 132, 136], [0, 2, 9, 64, 1, 11, 170, 4, 62, 194, 218, 28, 30, 149, 223, 38, 123, 40]),
    ([35, 38, 52, 60, 89, 95, 115], [0, 2, 135, 40, 170, 4, 191, 38, 194, 151, 30, 28, 218, 159, 216, 118, 240]),
    ([52, 59, 60, 62, 89, 95, 115], [0, 2, 62, 1, 210, 212, 170, 4, 279, 193, 194, 271, 153, 30, 28, 218, 161, 216, 118, 240]),
    ([52, 54, 59, 60, 77, 86, 112, 124, 128, 132], [62, 114, 112, 9, 13, 228, 123, 204, 40, 202, 180, 38, 265]),
    ([52, 54, 59, 77, 84, 86, 95, 124, 128, 132, 136], [7, 17, 64, 1, 3, 116]),
    ([52, 54, 59, 77, 84, 86, 124, 128, 132, 136], [2, 1, 19, 219, 237, 202, 64, 150, 30, 223, 62, 152, 38, 154, 34, 40, 291, 210]),
    ([14, 39, 86], [135, 287, 210, 234]),
    ([51, 77, 94, 97], [0, 2, 222, 220, 170, 4, 242, 196, 194, 218]),
    ([53, 77, 94, 119], [0, 2, 122, 170, 4, 1, 194, 198, 28, 218, 52, 242]),
    ([39, 53, 59, 77, 86, 95, 124, 128, 132, 136], [5, 115, 205, 23, 80, 104, 108, 67, 110, 112, 114, 29, 116, 234, 210, 212, 175, 207, 118, 216, 240]),
    ([38, 71, 95, 113, 136], [31, 116, 153, 177, 209, 118, 216, 240]),
    ([54, 59, 77, 84, 86, 119, 124, 128, 132, 136], [11, 5, 3, 209, 1, 151, 239, 114, 64, 112, 62, 40, 29, 38, 257, 253, 204, 228, 82, 27]),
    ([59, 77, 84, 86, 119, 124, 128, 132, 136], [1, 200, 7, 5, 211, 3, 153, 241, 64, 62, 40, 38, 259, 255, 58]),
    ([11, 15, 53, 59, 76, 84, 88], [261, 279, 57, 56]),
    ([10, 59, 60, 86], [158, 62, 38, 160, 40, 15]),
    ([10, 59, 84, 86], [1, 64, 234, 249, 253]),
    ([38, 53, 95, 113, 136], [11, 219]),
    ([55, 76, 83, 101, 124], [224, 104, 226, 106, 228]),
    ([14, 39, 52, 59, 71, 77, 95], [0, 2, 23, 83, 162, 42, 200, 4, 258, 164, 299, 323, 193, 225, 216, 240, 118, 116, 282, 140, 280, 142, 256, 264, 144, 232, 266, 146, 230, 244, 124, 254, 126, 278, 276, 252, 228, 204, 202, 32, 30, 54, 28, 52, 76, 246, 248, 80, 250]),
    ([77, 78, 80, 83, 111], [228, 43, 106, 128, 130, 252, 132, 254, 134, 256]),
    ([54, 59, 77, 80, 87, 111], [82, 1, 230, 232, 256, 110, 134, 132, 47, 108, 128, 106, 130]),
    ([78, 106, 127, 128], [108, 130, 106]),
    ([73, 91, 95, 101, 112, 137], [260, 140, 262, 142, 264, 144, 266, 146, 244, 76, 246]),
    ([80, 108, 129, 132], [132, 134, 252, 110, 228]),
    ([80, 105, 108, 128], [228, 108, 110]),
    ([14, 39, 52, 59, 77, 95], [0, 2, 13, 37, 173, 200, 98, 170, 4, 194, 218, 28, 30, 32, 202, 204, 9, 82, 258, 80, 92, 5, 138, 136, 112, 3, 1, 55, 106, 128, 130]),
    ([14, 39, 71, 95, 134], [39, 99, 162, 42, 258, 164, 282, 315, 116, 339, 209, 241, 118, 216, 240]),
    ([74, 76, 97, 104, 120], [100, 268, 270, 102, 104, 224, 106]),
    ([76, 104, 125, 128], [128, 130, 248, 106, 224]),
    ([76, 101, 104, 124], [224, 104, 106]),
    ([52, 59, 70, 76, 95, 104, 124], [0, 2, 98, 1, 191, 170, 4, 194, 218, 196, 78, 5, 102, 124, 126]),
    ([14, 39, 59, 71, 95, 130], [9, 49, 109, 280, 258, 278, 256, 254, 232, 230]),
    ([97, 98, 124], [100, 126, 124]),
    ([87, 113, 134, 141], [258, 282, 284, 116, 286]),
    ([59, 82, 87, 107], [230, 110, 232]),
    ([52, 59, 70, 76, 87, 95, 124, 128], [0, 2, 9, 98, 108, 170, 4, 1, 194, 228, 218, 204, 196, 28, 78, 30, 76, 32, 5, 202, 102, 35])]

def WD3 : List (List ℕ) := addAll WD2 WS2

theorem wc2 : chk O0 WD2 WS2 = true := by
  decide +kernel

def WS3 : List (List ℕ × List ℕ) := [
    ([14, 39, 52, 59, 95, 128], [0, 2, 21, 59, 276, 170, 4, 9, 194, 1, 218, 15, 128, 28, 108, 130, 30, 3, 248, 32, 228, 224, 226, 204, 202]),
    ([39, 52, 59, 66, 68, 76, 78, 81, 95], [0, 2, 204, 226, 191, 170, 4, 202, 194, 32, 30, 273, 28, 266, 218, 231, 216, 240, 264, 118, 142, 116, 140]),
    ([59, 80, 87, 109, 129], [232, 230, 254, 228, 252]),
    ([14, 39, 52, 59, 95, 101], [5, 27, 65, 201, 162, 42, 224, 164, 341, 365, 267, 3, 1, 31, 256, 136, 258, 138, 125, 92, 33, 98]),
    ([14, 39, 52, 59, 80, 95], [1, 7, 67, 203, 3, 33, 256, 136, 258, 138, 127, 260, 92, 140, 211, 262, 142, 266, 264]),
    ([52, 59, 70, 76, 79, 81, 87, 89, 95, 100, 129], [0, 2, 213, 98, 266, 132, 170, 4, 194, 218, 196, 78, 102, 17, 100, 248, 290, 250, 288, 252, 84, 264, 254, 134, 256, 136, 258, 138, 260, 92, 262]),
    ([10, 39, 52, 59, 95], [351, 3, 5, 11, 33, 71, 207, 42, 162, 164, 347, 371, 273, 9, 1, 31, 131, 280, 258, 256, 232, 230, 254, 252, 250, 274, 248, 272]),
    ([33, 39, 52, 56, 58, 76, 85, 118], [36, 113, 206, 208, 361, 210]),
    ([81, 104, 109, 129], [84, 252, 254]),
    ([12, 39, 52, 58, 71, 81, 87, 95, 100, 109, 113, 129], [2, 1, 232, 150, 201, 247, 279, 216, 240, 118, 116, 140, 142, 264, 144, 266, 146, 244, 124, 126, 248, 250, 226, 80, 289, 30, 152, 32, 34, 202, 3]),
    ([12, 39, 52, 58, 71, 81, 87, 95, 100, 113, 129], [1, 258, 132, 256, 134, 280, 110, 282, 86, 116, 203, 249, 281, 118, 216, 240]),
    ([108, 133, 136], [256, 136, 138]),
    ([12, 39, 71, 85, 87, 112], [275, 281]),
    ([52, 60, 66, 71, 81, 95, 100, 105, 112, 141], [2, 255, 287, 216, 240, 92, 264, 144, 68, 266, 146, 244, 124, 126, 248, 250, 226, 80, 251, 297, 202, 30, 32]),
    ([15, 52, 81, 95, 100, 105, 118, 143], [2, 266, 146, 244, 124, 126, 248, 250, 226, 80, 127, 299, 202, 30, 32]),
    ([12, 39, 52, 58, 71, 81, 87, 95, 100, 129], [9, 5, 149, 207, 86, 84, 232, 132, 110, 134, 7, 260, 140, 142, 3, 144, 1, 264, 262, 240, 238]),
    ([12, 39, 58, 71, 87, 95, 112, 119, 131], [7, 86, 232, 110, 134, 9, 260, 140, 142, 264, 262, 240, 238, 216, 293]),
    ([66, 71, 95, 113, 119], [263, 295, 216, 240, 264, 118, 142, 116, 140]),
    ([12, 39, 58, 71, 87, 95, 119, 131], [3, 1, 219, 258, 232, 86, 256, 110, 134]),
    ([58, 84, 87, 111, 131], [86, 232, 256, 134, 110]),
    ([39, 52, 58, 76, 81, 85, 96, 101, 118], [2, 311, 224, 226, 150, 30, 152, 32, 34, 202, 25]),
    ([12, 39, 52, 58, 71, 81, 87, 95, 101, 113, 131], [0, 2, 5, 258, 266, 3, 4, 150, 1, 225, 200, 271, 303, 216, 240, 118, 116, 140, 142, 144, 146, 244, 246, 222, 76, 52, 28, 30, 152, 32, 154, 34, 202, 36, 206, 395, 208, 210]),
    ([15, 52, 76, 81, 96, 101, 118], [2, 143, 315, 224, 226, 30, 202, 32]),
    ([10, 39, 52, 71, 81, 87, 95, 129], [0, 2, 33, 158, 15, 132, 4, 150, 3, 9, 21, 165, 266, 232, 86, 1, 160, 110, 200, 38, 134, 23, 260, 140, 142, 144, 146, 244, 246, 222, 76, 52, 28, 30, 152, 32, 34, 202, 36]),
    ([6, 10, 31, 39, 56, 58, 71, 87, 95], [154, 34, 158, 36, 206, 401, 38, 210, 160, 208, 67, 167, 232, 280, 258, 256]),
    ([10, 35, 39, 58, 71, 87, 95], [158, 38, 206, 160, 69, 169, 397, 280, 258, 210, 256, 208, 232]),
    ([58, 81, 84, 87, 128], [86, 84, 232, 108, 110]),
    ([10, 39, 52, 71, 81, 87, 95], [7, 41, 158, 1, 29, 237, 258, 276, 283, 315, 216, 240, 118, 116, 282, 280, 278, 256, 254, 108, 84]),
    ([34, 52, 70, 81, 95, 105], [0, 2, 301, 98, 170, 4, 150, 194, 218, 196, 28, 30, 152, 32, 34, 36, 202, 226, 200, 250, 224, 78, 248, 102, 63]),
    ([10, 35, 39, 58, 85], [158, 38, 206, 208, 160, 210, 405]),
    ([10, 39, 52, 81, 85, 87, 95], [0, 2, 5, 47, 1, 3, 305, 266, 98, 170, 4, 150, 194, 218, 196, 28, 30, 152, 32, 34, 36, 202, 226, 200, 224, 78, 102, 77, 67, 290, 75, 288, 43, 252, 132, 264, 134, 37, 256, 258, 260, 262, 92, 235, 255, 237]),
    ([10, 39, 52, 81, 87, 95], [0, 2, 1, 7, 49, 158, 9, 232, 98, 170, 4, 86, 132, 110, 194, 84, 23, 134, 218, 5, 258, 39, 196, 38, 260, 140, 160, 142, 257, 144, 92, 89, 262, 264, 266, 146, 244, 76, 124, 126, 78, 248, 80, 250]),
    ([15, 52, 60, 71, 81, 95, 100, 105, 112, 114, 141], [37, 144, 35, 264, 262, 240, 238]),
    ([71, 95, 114, 117], [240, 262, 238, 216, 327]),
    ([15, 34, 52, 60, 81, 95, 105, 112, 137], [0, 2, 11, 260, 140, 4, 150, 1, 142, 264, 3, 144, 266, 146, 23, 244, 200, 246, 222, 76, 52, 28, 30, 152, 32, 34, 202, 36]),
    ([15, 34, 52, 81, 95, 105, 114, 139], [0, 2, 13, 3, 142, 4, 150, 264, 144, 41, 266, 146, 25, 244, 200, 246, 222, 76, 52, 28, 30, 152, 32, 34, 202, 36]),
    ([39, 71, 86, 91, 113], [301, 236, 212, 234, 210]),
    ([34, 39, 52, 60, 81, 86, 95, 105, 137], [17, 133, 5, 1, 140, 3, 118, 240, 238, 216, 335]),
    ([82, 105, 110, 136], [138, 136, 112, 110, 134, 108, 132]),
    ([34, 39, 52, 60, 81, 82, 86, 95], [84, 3, 21, 1, 284, 114, 5, 116, 118, 286, 240, 120, 238, 43]),
    ([109, 110, 136], [112, 138, 136]),
    ([34, 39, 52, 60, 64, 81, 86, 95, 105, 109], [7, 25, 1, 284, 114, 9, 165, 116, 118, 212, 286, 120, 47]),
    ([39, 64, 71, 86, 95, 113, 136], [11, 167, 116, 284, 118, 212, 286, 120, 49]),
    ([10, 39, 52, 81, 95], [0, 2, 23, 73, 158, 145, 263, 170, 4, 150, 160, 194, 38, 7, 86, 208, 88, 210, 3, 69, 254, 276, 278, 280, 112, 282, 114, 1, 284, 116, 331, 218, 98, 286, 266, 196, 28, 288, 290, 30, 152, 32, 154, 34, 439, 202, 200, 103, 78]),
    ([50, 73, 76, 104, 120], [78, 76, 105]),
    ([35, 52, 58, 63, 77, 80, 87, 106, 128], [200, 179, 82, 119, 128]),
    ([10, 39, 52, 70, 95, 136], [0, 2, 5, 79, 158, 98, 170, 4, 150, 60, 194, 218, 196, 28, 30, 152, 32, 154, 34, 36, 33, 206, 38, 86, 445, 160, 210, 151, 232, 69, 117, 110, 1, 115, 3, 107, 78, 105, 124, 126, 102]),
    ([74, 76, 97, 104, 128], [109, 101, 107, 102]),
    ([10, 39, 52, 71, 76, 87, 95], [2, 9, 83, 158, 45, 60, 36, 12, 10, 47, 439, 30, 367, 54, 266, 78, 59, 132, 1, 119, 232, 71, 279, 61]),
    ([10, 39, 52, 87, 95, 105, 128, 136], [5, 11, 85, 121, 108, 276, 60, 232, 278, 361, 281, 280, 63, 103, 116, 327, 120, 118]),
    ([10, 39, 52, 87, 95, 105, 136], [1, 7, 13, 87, 228, 23, 132, 60, 61, 283, 363, 329, 361, 116, 118, 216, 240]),
    ([10, 39, 52, 87, 95, 136], [1, 9, 15, 89, 158, 5, 200, 284, 82, 179, 106, 128, 130, 252, 132, 134, 65, 79, 232, 77, 285, 116, 331, 286, 118, 120]),
    ([39, 71, 86, 95, 113, 136], [19, 210, 187, 234]),
    ([10, 39, 52, 95, 136], [2, 3, 13, 19, 93, 158, 1, 165, 114, 60, 160, 25, 38, 83, 131, 88, 421, 36, 129, 86, 82, 12, 106, 110, 135, 10, 128, 34, 183, 104, 449, 321, 30, 11, 54, 78]),
    ([26, 52, 78, 104, 128], [54, 106, 130, 128, 185, 379, 78, 13]),
    ([39, 71, 86, 95, 117, 137], [43, 240, 260, 216, 37, 371, 238]),
    ([15, 52, 56, 73, 78, 95, 116, 141], [264, 144, 211, 266, 146, 80, 244, 76, 246]),
    ([10, 39, 52, 86, 95], [0, 2, 7, 27, 101, 158, 173, 170, 4, 140, 60, 160, 194, 38, 429, 36, 82, 12, 10, 34, 32, 30, 54, 28, 52, 218, 3, 1, 142, 260, 118, 41]),
    ([12, 39, 71, 73, 87, 95, 101, 113, 137], [258, 282, 140, 280, 256, 232, 367, 81, 345, 377, 266, 216, 76, 240, 246, 118, 244, 142, 146, 144]),
    ([10, 39, 52, 71, 95], [0, 2, 3, 11, 21, 31, 105, 158, 67, 200, 4, 140, 82, 60, 36, 80, 12, 10, 69, 32, 30, 54, 28, 52, 1, 237, 260, 51, 142, 5])]

def WD4 : List (List ℕ) := addAll WD3 WS3

theorem wc3 : chk O0 WD3 WS3 = true := by
  decide +kernel

def WS4 : List (List ℕ × List ℕ) := [
    ([10, 39, 56, 73, 80, 89, 95, 112, 137], [92, 147, 260, 140, 262, 142, 264, 266, 387, 389]),
    ([10, 39, 52, 95], [0, 2, 3, 7, 15, 35, 109, 158, 98, 170, 4, 150, 60, 194, 218, 28, 30, 152, 32, 34, 36, 63, 38, 232, 160, 317, 1, 258, 282, 256, 280]),
    ([26, 52, 80, 95, 116, 141], [0, 2, 54, 264, 144, 4, 266, 146, 28, 395, 244, 52, 200, 76, 82, 246, 80]),
    ([59, 80, 87, 109, 133], [121, 232, 276, 230, 278, 254]),
    ([39, 52, 80, 87, 95, 109, 133, 139], [0, 2, 5, 349, 1, 232, 170, 4, 30, 311, 194, 28, 389, 218, 216, 357, 240, 118, 3, 142]),
    ([39, 52, 56, 87, 95, 113, 137], [0, 2, 7, 351, 258, 282, 140, 170, 4, 30, 280, 194, 28, 54, 256, 218, 52, 1, 232, 204, 313, 409, 95, 359, 391, 208, 266, 216, 210, 76, 240, 477, 118, 142, 144, 146, 244, 124, 246, 126, 101, 248, 128, 113, 130]),
    ([39, 52, 56, 95, 113, 137], [0, 2, 1, 9, 191, 353, 140, 170, 4, 30, 194, 28, 54, 218, 52, 21, 59, 118, 142, 7, 264, 144, 204, 266, 146, 244, 76, 124, 246, 126, 103, 248, 128, 84, 130, 86, 115, 88]),
    ([39, 52, 81, 86, 95, 113, 137], [0, 2, 1, 11, 193, 355, 140, 170, 4, 30, 194, 28, 54, 218, 52, 23, 61, 118, 142, 264, 144, 279, 266, 146, 244, 76, 124, 246, 126, 105, 248, 128, 84, 130, 86, 117, 88]),
    ([26, 52, 81, 95, 109, 116, 141], [0, 2, 54, 264, 144, 4, 266, 146, 28, 407, 244, 124, 52, 126, 76, 128, 246, 248, 80, 250, 130, 119]),
    ([39, 52, 57, 81, 87, 95, 113, 116, 133, 139], [0, 2, 15, 359, 258, 256, 170, 4, 30, 1, 232, 194, 28, 54, 288, 142, 218, 118, 367, 236, 321, 497, 212, 230, 473, 188, 164, 162, 283, 335, 467, 290, 100, 202, 268, 270, 200, 175, 78, 102]),
    ([39, 52, 81, 95, 113, 137], [0, 2, 5, 7, 17, 361, 258, 282, 140, 170, 4, 30, 280, 1, 194, 28, 256, 240, 218, 232, 216, 401, 323, 395, 230, 208, 254, 184, 278, 182, 276, 180, 123, 471, 202, 226, 200, 250, 224, 274, 248, 272]),
    ([59, 80, 87, 113, 137], [258, 282, 280, 15, 256]),
    ([39, 52, 95, 113, 137], [0, 2, 3, 11, 21, 365, 140, 170, 4, 30, 60, 194, 28, 1, 135, 289, 218, 33, 71, 264, 118, 142]),
    ([39, 52, 95, 137], [0, 2, 1, 23, 367, 260, 140, 170, 4, 30, 142, 194, 28, 54, 144, 218, 52, 79, 265, 21, 264, 9, 289, 84, 117, 266, 146, 244, 76, 246]),
    ([39, 52, 81, 95, 108, 112, 116, 141], [1, 125, 264, 291, 110, 84, 134, 108, 132]),
    ([81, 82, 108, 132], [84, 110, 134, 108, 132]),
    ([11, 39, 58, 71, 83, 108, 112], [431, 86, 327, 88, 92, 335, 381]),
    ([39, 52, 81, 95, 108, 112, 116], [0, 2, 5, 7, 31, 375, 131, 170, 4, 30, 288, 3, 280, 194, 28, 54, 297, 218, 290, 1, 173, 343, 204, 351, 226, 200, 100, 224, 78, 102]),
    ([15, 39, 50, 52, 59, 81, 112, 142], [2, 495, 345, 377, 200, 204, 226, 30, 427, 224, 78, 301, 102, 290, 100]),
    ([39, 52, 81, 95, 112, 116], [0, 2, 3, 11, 35, 379, 170, 4, 30, 21, 77, 194, 28, 54, 288, 114, 218, 232, 277, 1, 335, 341, 208, 387, 90, 92]),
    ([39, 58, 67, 109, 112, 136], [79, 114, 343, 232]),
    ([39, 52, 81, 95, 112], [0, 2, 3, 15, 39, 383, 240, 170, 4, 30, 284, 194, 28, 54, 218, 95, 281, 216, 286, 423, 288, 5, 1, 9, 11, 139]),
    ([66, 71, 95, 113, 115, 140], [393, 425, 216, 240, 118]),
    ([39, 58, 67, 83, 87], [349, 86]),
    ([15, 39, 50, 52, 67, 81, 83, 87, 142], [1, 204, 313, 365, 497, 202, 290, 100, 226, 200, 224, 78, 102]),
    ([81, 82, 108, 136], [19, 147]),
    ([39, 52, 81, 95], [0, 2, 9, 25, 49, 393, 170, 4, 30, 116, 284, 194, 28, 54, 286, 218, 7, 288, 67, 255, 531, 212, 507, 188, 164, 162, 3, 1, 232, 355, 230]),
    ([39, 71, 84, 95, 109, 136], [232, 69, 93, 114]),
    ([26, 52, 80, 108, 136], [54, 153, 201, 199, 67, 82, 200, 447, 78, 81]),
    ([39, 71, 86, 95, 111, 136], [73, 114]),
    ([26, 52, 59, 80, 85, 87, 109], [54, 175, 230, 228, 71, 82, 200, 195, 217, 451, 78, 187, 102]),
    ([39, 52, 95], [0, 2, 9, 35, 59, 403, 170, 4, 30, 5, 101, 194, 28, 218, 3, 7, 1, 365, 461, 411, 443, 208, 216, 90, 240, 92, 118, 116]),
    ([10, 33, 38, 58, 80], [431, 36, 60]),
    ([52, 59, 77, 80, 87, 111], [200, 217]),
    ([52, 70, 80, 87, 95, 109, 111], [0, 2, 5, 232, 170, 4, 150, 194, 218, 28, 30, 409, 152, 32, 34, 3, 1, 183, 189, 230, 203, 228]),
    ([52, 80, 87, 95, 109, 136], [7, 421, 109, 1, 241, 391]),
    ([52, 71, 80, 87, 95, 137], [2, 9, 423, 140, 150, 393, 397, 49, 421, 453, 216, 240, 118, 142, 67, 30, 413, 152, 32, 7, 34]),
    ([52, 80, 87, 95, 109], [2, 3, 11, 1, 5, 425, 258, 112, 260, 140, 92, 67, 262, 142, 69, 264, 30, 266, 415, 439, 441]),
    ([52, 58, 70, 81, 95, 109], [0, 2, 13, 98, 170, 4, 150, 194, 218, 196, 28, 30, 417, 152, 32, 443, 34, 139, 441, 36, 179, 202, 200, 101, 78]),
    ([52, 58, 81, 89, 95, 109], [2, 1, 15, 399, 403, 163, 249, 266, 150, 427, 459, 140, 216, 240, 118, 142, 61, 144, 30, 146, 419, 152, 32, 244, 124, 445, 34, 126, 36, 128, 202, 226, 200, 224, 248, 250, 130, 181]),
    ([52, 71, 87, 95, 109], [2, 5, 17, 431, 232, 1, 204, 401, 405, 230, 165, 251, 258, 429, 461, 254, 266, 282, 140, 216, 280, 240, 278, 118, 276, 142, 183, 63, 144, 30, 146, 32, 244, 124, 202, 126, 226, 200, 250, 224, 248]),
    ([52, 87, 95, 109], [0, 2, 1, 7, 19, 433, 3, 170, 4, 204, 194, 218, 28, 30, 32, 202, 226, 200, 224, 191, 203, 248, 130, 128]),
    ([52, 59, 70, 81, 87, 95], [0, 2, 21, 204, 435, 170, 4, 194, 218, 28, 30, 32, 202, 226, 200, 224, 193, 205, 248, 130, 128]),
    ([52, 70, 81, 87, 95], [0, 2, 1, 3, 23, 98, 437, 170, 4, 150, 194, 218, 196, 28, 30, 427, 152, 32, 453, 34, 149, 451, 36, 266, 202, 200, 117, 78, 290, 111, 288, 252, 132, 264, 134, 183, 256, 258, 260, 92, 262]),
    ([38, 71, 87, 95, 108], [439, 409, 258, 259, 256, 282, 280]),
    ([59, 80, 87, 89, 119, 137], [67, 92, 260, 140, 262, 142, 264]),
    ([50, 59, 73, 76, 80, 87, 89, 95, 108], [78, 76, 266, 1, 189, 237, 117, 235]),
    ([52, 87, 95], [0, 2, 11, 31, 5, 7, 445, 98, 170, 4, 150, 194, 218, 196, 28, 30, 435, 152, 32, 34, 29, 1, 27, 200, 258, 82, 92, 80, 241, 191, 239, 237, 291, 106, 128, 130]),
    ([52, 59, 80, 86, 108, 136], [2, 39, 88, 30, 257, 437]),
    ([52, 77, 80, 83, 111], [200, 251, 82]),
    ([52, 59, 80, 89, 95, 136], [5, 37, 3, 234, 139, 114, 271, 116, 287, 64, 230, 1, 254, 228, 231, 235, 252]),
    ([52, 59, 70, 76, 80, 95, 109], [0, 2, 7, 98, 170, 4, 194, 218, 196, 28, 78, 30, 76, 443, 263, 230, 254, 228, 252, 127]),
    ([52, 59, 76, 80, 89, 95, 109], [2, 1, 3, 9, 41, 425, 429, 189, 266, 453, 140, 485, 495, 216, 30, 240, 445, 118, 265, 142, 230, 144, 254, 228, 146, 252, 239, 244, 124, 126]),
    ([52, 59, 71, 80, 89, 95, 109], [2, 1, 5, 11, 43, 431, 140, 455, 487, 216, 240, 118, 142, 101, 30, 447, 267, 230, 7, 254, 228, 112, 278, 252, 276]),
    ([52, 59, 80, 89, 95, 109], [0, 2, 1, 3, 13, 170, 4, 194, 218, 28, 30, 449, 269, 230, 9, 254, 228, 112, 278, 252, 276]),
    ([52, 59, 80, 89, 95], [0, 2, 1, 9, 15, 234, 170, 4, 88, 140, 271, 64, 194, 451, 297, 30, 142, 105, 28, 163, 218]),
    ([29, 38, 52, 58, 80], [2, 453, 32, 47, 150, 34, 152]),
    ([52, 80, 89, 95], [0, 2, 3, 51, 1, 439, 170, 4, 30, 495, 194, 28, 218, 435, 463, 216, 285, 240, 140, 109, 118, 142]),
    ([26, 52, 80, 95, 114, 139], [0, 2, 142, 170, 4, 111, 194, 28, 169, 218]),
    ([26, 52, 80, 95, 137], [0, 2, 3, 140, 170, 4, 1, 194, 28, 260, 218, 236, 118, 240, 238, 216, 499])]

def WD5 : List (List ℕ) := addAll WD4 WS4

theorem wc4 : chk O0 WD4 WS4 = true := by
  decide +kernel

def WS5 : List (List ℕ × List ℕ) := [
    ([26, 52, 80, 95], [0, 2, 1, 63, 25, 57, 170, 4, 159, 114, 291, 194, 28, 218]),
    ([52, 80, 95], [2, 1, 27, 59, 30, 9, 463, 283, 230, 88, 254, 228, 252, 276, 278, 280, 112, 282, 23, 114, 293, 19]),
    ([10, 38, 71, 81, 86, 95, 136], [295, 114, 163, 73, 88, 86, 285]),
    ([52, 55, 81, 109, 125], [200, 226, 128, 224, 248, 250, 130, 229]),
    ([10, 33, 38, 56, 81], [36, 495, 204]),
    ([71, 95, 114, 124, 139], [183, 142, 264, 144, 266, 146, 244, 124, 126]),
    ([52, 55, 58, 71, 95, 109, 137], [9, 53, 5, 140, 1, 260, 236, 118, 240, 238, 216, 513]),
    ([52, 55, 58, 71, 95, 137], [1, 11, 39, 200, 226, 88, 224, 86, 110, 84, 108, 250, 274, 248, 272]),
    ([38, 71, 93, 113], [216, 517, 461, 238, 236]),
    ([29, 52, 71, 95], [2, 479, 32, 15, 43, 75, 13, 150, 140, 152, 34, 9, 202, 3, 299, 88, 11, 7, 260, 1, 240, 118, 487, 236, 463]),
    ([52, 71, 95, 109, 113], [2, 1, 17, 77, 3, 311, 240, 30, 123, 140, 142, 95, 118, 465, 236]),
    ([52, 71, 95, 109], [2, 1, 3, 19, 47, 30, 114, 181, 260, 140, 195, 142, 125]),
    ([52, 71, 95, 112, 137], [0, 2, 1, 5, 21, 49, 81, 260, 140, 4, 30, 88, 13, 197, 142, 28, 54, 264, 144, 52, 403, 266, 146, 76, 86, 535, 244, 246, 84, 80, 248, 250]),
    ([52, 71, 95, 112], [2, 1, 3, 7, 23, 51, 83, 21, 467, 30, 95, 243, 88, 54, 86, 204, 569, 202, 226, 200, 224, 537, 78, 102, 273, 248, 128, 250, 130, 252, 132, 134]),
    ([52, 71, 95, 114], [0, 2, 1, 5, 9, 25, 53, 85, 201, 319, 4, 30, 88, 140, 28, 54, 17, 142, 52, 264, 144, 266, 146, 539, 244, 76, 200, 246, 248, 80, 250, 84, 86, 309, 204, 202, 571, 599, 234, 180, 64, 62]),
    ([52, 71, 95], [1, 3, 87, 13, 240, 118, 236, 475, 94]),
    ([52, 95], [0, 2, 1, 29, 57, 89, 98, 170, 4, 150, 194, 218, 196, 28, 30, 493, 152, 32, 34, 23, 202, 226, 200, 224, 78, 102, 76, 279, 25, 248, 88, 250, 313, 86, 84]),
    ([52, 55, 81, 105, 129], [200, 226, 250, 274, 224, 248, 272]),
    ([52, 81, 82, 108, 115], [2, 3, 557, 575, 105, 125, 84, 110, 256, 260, 150, 30, 561, 108, 258, 152, 158, 1, 34, 202, 27, 36, 335, 38, 160]),
    ([10, 33, 56, 58, 81, 85], [29, 219, 36]),
    ([48, 76, 94, 100, 117, 140], [120, 288, 290, 122, 100, 102, 220, 78, 196]),
    ([48, 52, 58, 81, 108, 115, 117], [2, 5, 9, 563, 581, 86, 88, 150, 30, 567, 152, 34, 3, 202, 226, 200, 224, 1, 286, 284, 260, 287, 258, 280, 256]),
    ([87, 108, 115, 141], [286, 284, 260, 289, 258, 280, 256]),
    ([48, 52, 58, 80, 106, 117, 128, 140], [2, 13, 567, 585, 60, 108, 120, 288, 150, 30, 571, 122, 290, 152, 53, 158, 100, 268, 154, 34, 270, 36, 206, 38, 639, 160, 210, 345, 195, 5, 299]),
    ([48, 52, 58, 108, 115, 117], [2, 5, 15, 569, 587, 60, 150, 30, 55, 573, 152, 158, 34, 36, 229, 38, 86, 160, 110, 347, 3, 1, 313, 265, 256, 260, 258]),
    ([52, 58, 80, 85], [2, 17, 571, 589, 60, 150, 30, 575, 152, 57, 231, 34, 36]),
    ([48, 52, 58, 85, 117, 140], [2, 1, 19, 573, 591, 150, 30, 577, 152, 34, 13, 202, 226, 200, 224, 11]),
    ([48, 52, 55, 81, 117, 140], [21, 200, 226, 13, 224]),
    ([48, 52, 81, 86, 117, 140], [2, 1, 23, 577, 595, 150, 30, 202, 581, 152, 158, 34, 47, 36, 355, 38, 160]),
    ([48, 52, 58, 109, 117, 140], [2, 5, 25, 579, 597, 232, 1, 150, 30, 583, 65, 60, 152, 158, 357, 34, 160, 36, 38]),
    ([52, 58, 80, 109], [2, 9, 27, 581, 599, 60, 232, 150, 30, 585, 152, 67, 158, 34, 359, 160, 36, 38]),
    ([10, 33, 56, 58, 81, 109], [23, 53, 158, 36, 232, 361, 160, 38]),
    ([10, 35, 58, 109], [551, 158, 38, 245, 232, 363, 160]),
    ([109, 132, 137], [112, 280, 282]),
    ([52, 55, 81, 105, 133], [33, 108, 278, 276]),
    ([48, 52, 58, 115, 117], [2, 21, 9, 11, 37, 591, 609, 286, 150, 30, 595, 284, 152, 5, 3, 34, 36, 202, 1, 293, 84, 276, 254, 278]),
    ([52, 55, 81, 109, 137], [5, 3, 295, 84, 276, 254, 278]),
    ([48, 52, 81, 115, 117], [3, 41, 595, 204, 599, 202, 19, 286, 284, 1, 29, 88, 355]),
    ([10, 59, 86, 108], [357, 88]),
    ([48, 52, 55, 83, 117, 140], [23, 45, 200, 228, 37, 120, 288, 122, 331, 290, 100, 270, 268]),
    ([48, 52, 80, 83, 117, 140], [1, 47, 228, 82, 120, 288, 122, 106, 290, 100, 268, 270, 397, 104, 39]),
    ([48, 78, 94, 104, 117, 140], [106, 120, 288, 290, 122, 268, 100, 270, 399, 104, 41]),
    ([59, 80, 87, 115, 137], [181, 260]),
    ([48, 52, 108, 115, 117], [11, 15, 53, 607, 611, 9, 1, 41, 303, 288, 120, 351, 290, 122, 349, 268, 100, 3, 270, 82, 200, 45, 339]),
    ([10, 59, 84, 109], [369, 232]),
    ([48, 52, 115, 117], [3, 15, 19, 57, 611, 615, 1, 230, 9, 254, 228, 286, 252, 284, 276, 23, 278]),
    ([10, 59, 90, 109, 114, 132], [25, 251, 116, 114, 92, 563, 527, 671]),
    ([52, 59, 90, 109, 114], [61, 615, 619, 1, 5, 230, 254, 278, 276, 252, 228, 25, 204, 202]),
    ([10, 59, 87, 88], [567, 531, 675]),
    ([52, 59, 90, 114], [3, 65, 619, 623, 21, 1, 92, 258, 116, 282, 256, 280]),
    ([10, 33, 58, 87, 88, 108, 132], [158, 571, 90, 535, 160, 517, 208, 38, 86, 36, 189, 60]),
    ([10, 33, 58, 87, 90, 108, 114, 132], [1, 92, 116, 280, 258, 282]),
    ([52, 87, 90, 108, 114], [2, 5, 71, 625, 643, 150, 30, 629, 152, 158, 34, 1, 256, 258, 92, 575, 539, 521, 160, 519, 38, 86, 36, 202, 60, 35, 84]),
    ([52, 81, 82, 86, 133], [2, 73, 627, 645, 84, 37, 150, 30, 631, 202, 152, 158, 34, 97, 36, 405, 38, 160]),
    ([52, 58, 80, 86], [2, 75, 629, 647, 60, 150, 30, 633, 152, 115, 158, 34, 407, 160, 36, 38]),
    ([52, 90, 108, 114], [5, 11, 88, 1, 86, 3, 199]),
    ([48, 52, 117], [2, 21, 79, 633, 651, 262, 150, 30, 1, 13, 637, 152, 47, 51, 34, 36, 202, 39, 271, 116, 114, 92, 583, 232, 90, 547, 529, 208]),
    ([39, 52, 58, 85, 87, 116, 136], [171, 481, 118, 116, 92, 549, 90, 531, 208]),
    ([52, 58, 81, 87, 109, 116], [2, 83, 637, 655, 232, 96, 150, 30, 641, 152, 51, 34, 36, 202, 43, 1, 587, 561, 94, 118, 92, 116]),
    ([52, 90, 108, 116], [7, 118])]

def WD6 : List (List ℕ) := addAll WD5 WS5

theorem wc5 : chk O0 WD5 WS5 = true := by
  decide +kernel

def WS6 : List (List ℕ × List ℕ) := [
    ([38, 67, 87], [565, 591]),
    ([52, 58, 81, 87, 116], [2, 5, 89, 643, 661, 3, 96, 150, 30, 647, 94, 152, 158, 1, 195, 721, 154, 34, 211, 84, 697, 53, 202, 36, 206, 38, 715, 160, 188, 162, 164]),
    ([52, 59, 90, 116], [25, 118]),
    ([52, 59, 87, 116], [1, 93, 647, 96, 94, 651, 5, 725, 705, 42, 701, 162, 164]),
    ([52, 87, 116], [2, 1, 5, 67, 95, 649, 667, 9, 96, 150, 30, 60, 653, 94, 152, 158, 727, 154, 34, 703, 36, 206, 38, 721, 160, 188, 162, 164]),
    ([52, 58, 86, 108], [21, 88, 86, 23, 219]),
    ([67, 86, 89], [577, 212, 234, 210]),
    ([52, 58, 86, 110], [2, 3, 25, 101, 655, 673, 293, 150, 30, 61, 659, 202, 152, 71, 34]),
    ([52, 86, 110], [1, 103, 657, 661, 59, 417, 295, 112, 230, 254, 278, 276, 252, 228, 63, 204, 202]),
    ([86, 91, 92, 113], [236, 94, 5]),
    ([52, 116], [2, 11, 107, 661, 679, 96, 150, 30, 3, 114, 665, 1, 152, 15, 21, 118, 34, 31, 77, 116, 67, 202]),
    ([52, 58, 86], [0, 2, 1, 5, 11, 29, 33, 109, 663, 681, 114, 170, 4, 150, 30, 667, 194, 152, 77, 218, 34, 36, 242, 202, 69, 226, 200, 284, 116, 224, 286, 288, 120, 290, 122, 100, 220, 102]),
    ([52, 59, 81, 83, 109, 113], [0, 2, 3, 31, 111, 665, 204, 170, 4, 202, 194, 71, 137, 200, 218, 284, 116, 421, 242, 286, 288, 120, 290, 122, 100, 220, 102]),
    ([52, 86], [0, 2, 3, 5, 9, 33, 113, 667, 114, 170, 4, 671, 194, 69, 427, 218, 230, 242, 1, 167, 254, 228, 252, 401, 276, 278, 79, 284, 116, 286, 471, 288, 290, 122, 403, 220]),
    ([72, 76, 94, 104, 117, 140], [120, 288, 290, 122, 405, 220]),
    ([12, 71, 85, 87, 89, 112], [365, 591]),
    ([52, 59, 109], [0, 2, 5, 11, 39, 119, 673, 232, 170, 4, 677, 230, 194, 55, 158, 218, 1, 242, 7, 249, 258, 116, 173, 228, 284, 286, 3]),
    ([31, 51, 59, 72, 94, 108, 117, 140], [120, 288, 290, 122, 268, 100, 451, 220, 270, 102, 5, 224, 272, 104, 274, 417, 226, 204, 202]),
    ([52, 59], [0, 2, 3, 9, 15, 43, 123, 677, 170, 4, 194, 218, 242, 52, 1, 111, 45, 262]),
    ([52, 108, 114], [17, 47, 262]),
    ([52, 108], [0, 2, 1, 3, 13, 19, 47, 127, 681, 699, 115, 170, 4, 150, 30, 120, 685, 122, 288, 194, 152, 290, 100, 218, 34, 268, 270, 242, 272, 220, 52, 222, 102, 11, 224, 104, 274, 423, 347, 226, 121, 202]),
    ([72, 94, 100, 117, 140], [120, 288, 290, 122, 100, 220, 102]),
    ([52], [0, 2, 3, 7, 17, 23, 51, 103, 131, 685, 703, 170, 4, 150, 30, 232, 689, 194, 152, 99, 158, 218, 34, 36, 242, 202, 91, 226, 200, 284, 224, 1, 286, 262, 116, 92, 379, 635]),
    ([79, 81, 100, 109, 125], [248, 128, 250, 130, 389]),
    ([58, 85, 87, 88], [639, 90, 603, 585, 208]),
    ([81, 104, 109, 133], [393, 84, 254, 278, 276]),
    ([105, 128, 133], [108, 276, 278]),
    ([79, 81, 100, 105, 109, 129], [7, 250, 274, 272]),
    ([81, 100, 105, 109, 129], [11, 1, 226, 80, 56]),
    ([101, 124, 129], [104, 272, 274]),
    ([50, 72], [0, 2, 15, 198, 52, 4, 28]),
    ([51, 77, 94, 101, 143], [17, 479, 222, 477, 246, 146, 244]),
    ([51, 81, 94, 101, 143], [19, 1, 224, 56, 226]),
    ([100, 103, 129], [248, 274, 272]),
    ([94, 96, 124, 143], [122, 146, 244, 124, 126]),
    ([72, 94, 100, 124, 143], [1, 437, 220, 102]),
    ([87, 89, 108, 110, 117, 141], [147, 258, 92, 262]),
    ([79, 81, 94, 100, 117, 125, 141], [27, 248, 128, 250, 130, 717, 252, 84, 132, 134, 256, 1, 234, 88, 64, 86, 477, 62, 204, 719, 765, 180]),
    ([72, 81, 94, 117, 141], [31, 15, 144, 11, 5, 1, 80, 226, 56]),
    ([30, 55, 60, 80, 86, 100, 108], [33, 671, 58, 481, 62, 180, 769]),
    ([76, 80, 86, 94, 100, 108], [2, 35, 56, 88, 745, 150, 234, 64, 1, 725, 176, 123, 785, 152, 210, 34, 255]),
    ([76, 80, 94, 100, 108, 117, 129, 141], [1, 467, 256, 9, 673, 90, 637, 725, 747, 208, 619, 228, 230]),
    ([55, 58, 80, 100, 109], [39, 677, 60, 751, 759, 139]),
    ([80, 83, 109, 129], [228, 254, 252]),
    ([76, 80, 94, 100, 117, 129, 141], [43, 5, 56, 1, 3, 443, 230, 119, 753, 733, 779, 234, 58, 180, 64, 62]),
    ([55, 80, 94, 100, 109, 129, 133], [5, 3, 323, 230, 491, 755, 735, 781, 234, 58, 180, 64, 62]),
    ([80, 94, 100, 117, 125, 141], [2, 47, 248, 128, 150, 130, 3, 132, 80, 250, 82, 252, 134, 1, 256, 735, 19, 234, 88, 64, 13, 737, 176, 135, 152, 60, 34, 555, 267, 511]),
    ([55, 58, 80, 108, 117, 141], [2, 49, 60, 150, 557, 58, 761, 176, 769, 152, 701, 34, 513, 649, 21, 169, 256, 111, 262]),
    ([59, 80, 87, 113, 114], [313, 116]),
    ([55, 80, 87, 94, 108, 117, 141], [3, 173, 262, 1, 92, 121, 689, 743, 653, 787, 58]),
    ([76, 80, 94, 108, 117, 141], [55, 56, 1, 5, 143, 88, 767, 58, 757, 791, 180, 234, 62, 64]),
    ([76, 80, 83, 109, 125], [15, 228, 477]),
    ([59, 76, 80, 82, 94, 109], [59, 230, 783, 56, 135, 232, 771, 234, 58, 795, 64, 180, 62]),
    ([51, 80, 94, 117, 125, 141], [61, 13, 144, 43, 5, 56, 3, 1, 60, 58, 751, 161, 781]),
    ([72, 94, 117, 141], [63, 31, 47, 1, 144, 37, 49, 45, 481, 491, 56, 228, 3, 60, 58, 753, 163, 783]),
    ([94, 117, 141], [0, 2, 65, 1, 242, 170, 4, 194, 218, 196, 28, 198]),
    ([117, 141], [67, 1, 240, 731, 405, 216, 286, 733, 284, 831, 238, 260, 807, 236, 215, 399, 477, 212, 187, 232, 280, 188, 655, 345, 164, 625, 162]),
    ([59, 67, 81, 87, 109], [69, 113, 833, 627, 42, 809, 162, 164]),
    ([59, 81, 95, 109, 117], [71, 735, 240, 409, 216, 737, 1, 103, 238, 236, 260, 114, 395]),
    ([59, 81, 109, 117], [0, 2, 73, 1, 5, 120, 170, 4, 533, 56, 194, 226, 224, 75, 197, 242, 218])]

def WD7 : List (List ℕ) := addAll WD6 WS6

theorem wc6 : chk O0 WD6 WS6 = true := by
  decide +kernel

def WS7 : List (List ℕ × List ℕ) := [
    ([59, 94, 109, 117], [0, 2, 75, 1, 9, 120, 170, 4, 535, 15, 228, 91, 288, 290, 194, 391, 242, 196, 218]),
    ([67, 86, 91, 109, 115], [109, 236, 260, 114, 401]),
    ([59, 109, 117], [79, 3, 5, 240, 743, 417, 216, 745, 238, 1, 123, 357, 479, 232, 280, 230, 503, 605, 589, 130, 128]),
    ([95, 109, 117], [81, 745, 240, 1, 419, 216, 747, 238, 3, 125, 669, 232]),
    ([55, 56, 58, 109], [83, 58, 795, 183, 803]),
    ([109, 117], [0, 2, 85, 3, 5, 17, 120, 170, 4, 545, 56, 1, 60, 194, 226, 224, 87, 209, 242, 218]),
    ([76, 101, 108, 124], [87, 505, 56, 73, 529, 110, 108]),
    ([94, 117], [0, 2, 89, 23, 3, 120, 170, 4, 549, 288, 290, 122, 194, 268, 100, 270, 1, 91, 213, 242, 218]),
    ([19, 55, 58, 80, 100], [91, 729, 60, 599, 803, 811, 162, 743, 164, 42]),
    ([19, 55, 56, 58], [93, 601, 58, 805, 162, 813, 164, 745, 42]),
    ([38, 58, 81, 93, 95, 108, 115], [95, 759, 291, 88, 243, 86, 260, 329]),
    ([39, 81, 86, 117], [97, 561, 655, 7, 11, 761, 391, 331, 88, 86]),
    ([55, 58, 100, 117], [99, 9, 13, 240, 763, 437, 216, 765, 863, 839, 7, 3, 226, 1, 337, 687, 451, 84, 77, 250]),
    ([14, 19, 39], [162, 42, 164]),
    ([19, 39, 55, 59], [103, 1, 847, 611, 837, 815]),
    ([55, 100, 117], [105, 5, 15, 19, 240, 769, 216, 771, 869, 845, 1, 253, 711, 719]),
    ([38, 67, 76, 80, 95, 108], [107, 151, 717, 56, 88, 821, 825, 819, 843, 58, 180]),
    ([76, 117], [109, 56, 3, 19, 23, 240, 773, 224, 216, 226, 775, 1, 873, 849, 5, 15, 60]),
    ([39, 55, 117], [111, 21, 25, 240, 775, 449, 216, 777, 875, 851, 7, 17, 60, 13, 349, 345, 365, 260, 256, 258]),
    ([39, 58, 81, 117], [113, 15, 23, 27, 240, 777, 451, 216, 779, 351, 347, 367, 260, 256, 258]),
    ([87, 108, 115, 137], [260, 258, 282, 256, 280]),
    ([39, 54, 58, 67, 77, 80, 87, 108, 115], [355, 82, 1, 499, 547, 601, 110, 551, 128]),
    ([39, 58, 117], [119, 5, 7, 9, 29, 33, 240, 783, 82, 457, 216, 785, 1, 413, 88, 501, 86, 549, 603, 110, 553, 128]),
    ([39, 86, 117], [121, 1, 23, 585, 695, 11, 31, 35, 53, 120, 785, 415, 503, 551, 88, 573, 549, 128, 106, 130]),
    ([39, 117], [123, 1, 3, 33, 37, 787, 461, 7, 505, 280, 547, 681, 697, 553, 551, 633, 106, 128, 130]),
    ([36, 59, 60, 86, 88, 108, 119, 120, 136], [125, 213, 705, 507, 837, 833, 14, 831, 58, 204, 575, 82, 555, 577, 553, 128, 106, 130]),
    ([117], [127, 3, 17, 37, 41, 59, 240, 120, 791, 275, 323, 733, 821, 465, 88, 288, 216, 290, 260, 64, 793, 509, 40, 891, 1, 867, 31, 86, 60, 33, 557, 82, 611, 110, 561, 128]),
    ([38, 58, 78, 80, 86, 108, 128, 136], [129, 1, 557, 88, 106, 130, 128, 611, 104, 93, 56, 573, 761, 847, 699]),
    ([38, 58, 80, 86, 108, 128, 136], [131, 1, 60, 82, 58, 843, 783, 851]),
    ([58, 80, 86, 108, 132, 136], [133, 60, 563, 1, 597, 88, 641, 56, 86, 617, 82, 110, 128, 567]),
    ([58, 80, 86, 132, 136], [135, 7, 1, 112, 114, 116, 118, 57, 719]),
    ([58, 80, 86, 136], [137, 9, 1, 519, 461, 114, 116, 118, 59, 721]),
    ([86, 109, 115], [139, 11, 118, 723, 61]),
    ([31, 56, 58, 109], [2, 141, 853, 176, 241, 150, 152, 36, 34]),
    ([77, 94, 101, 143], [0, 2, 143, 125, 170, 4, 198, 127, 194, 28, 242, 218]),
    ([58, 80, 86, 109], [145, 17, 7, 60, 5, 3, 61, 783, 56, 140, 142, 264, 144, 146, 1, 266, 244, 246, 222, 76, 129]),
    ([56, 58, 75, 77, 82, 95, 96, 101, 108, 139], [147, 19, 246, 811, 244, 284, 268, 270, 301, 31, 260, 118, 173, 479, 295]),
    ([55, 56, 58, 86], [149, 657, 58, 613, 861, 801, 869]),
    ([31, 58, 80, 86], [2, 151, 863, 176, 60, 150, 158, 152, 34, 371, 36, 615, 38, 160]),
    ([77, 86, 94, 101, 137], [25, 9, 96, 140, 144, 142, 260, 118, 179]),
    ([39, 71, 86, 115, 137], [27, 260, 118, 487]),
    ([56, 58, 77, 82, 95, 96, 101, 108, 139], [9, 222, 76, 141]),
    ([58, 80, 86], [159, 31, 7, 13, 21, 797, 60, 9, 88, 56, 5, 140, 86, 1, 823, 266, 264, 142, 3, 260, 118, 307, 185]),
    ([38, 58, 86, 95, 115], [33, 1, 21, 88, 65, 118, 86, 187, 395, 260]),
    ([77, 95, 101, 141], [35, 264, 144, 266, 146, 244, 246, 222, 76, 147]),
    ([58, 79, 86, 100, 108], [5, 88, 86, 419, 84, 157, 250, 143]),
    ([86, 109, 132], [27, 265, 491, 116, 114]),
    ([86, 114, 135, 136], [116, 138, 114]),
    ([77, 86, 101, 137, 141], [7, 17]),
    ([81, 86, 109], [173, 5, 33, 167, 165, 136, 3, 161, 140, 142, 1, 224, 56, 226]),
    ([76, 81, 101], [175, 224, 56, 226]),
    ([58, 86, 101], [177, 17, 3, 88, 1, 86, 411, 5, 23, 140, 142, 15, 841, 21]),
    ([58, 86], [179, 1, 19, 5, 13, 80, 226, 56]),
    ([81, 86], [181, 7, 1, 269, 88, 893, 204, 889, 917, 180, 234, 62, 64]),
    ([55, 86, 100, 108], [183, 1, 3, 271, 88, 895, 149, 64, 58, 234, 891]),
    ([54, 80, 100], [185, 82, 56, 80]),
    ([57, 84, 86], [187, 7, 633, 899, 895, 923, 234, 180, 64, 62]),
    ([80, 83, 109, 133], [147, 254, 278, 276]),
    ([86, 100], [191, 9, 11, 5, 7, 23, 1, 230, 3, 267, 58, 903]),
    ([86, 109], [193, 1, 11, 13, 25, 53, 3, 230, 136, 23, 5, 269, 140, 905, 142, 58, 21, 56])]

def WD8 : List (List ℕ) := addAll WD7 WS7

theorem wc7 : chk O0 WD7 WS7 = true := by
  decide +kernel

def WS8 : List (List ℕ × List ℕ) := [
    ([86, 137], [195, 67, 1, 3, 15, 283, 88, 140, 907, 7, 58, 56, 23, 41, 142, 859, 39, 260, 118, 343, 221]),
    ([86], [197, 1, 3, 15, 17, 285, 88, 909, 579, 627, 625, 9, 58, 82, 56, 679, 106, 128, 130]),
    ([77, 78, 80, 108, 128], [627, 681, 106, 128, 130]),
    ([77, 101, 141], [37, 57, 144]),
    ([108, 137, 140], [5, 87, 140, 142]),
    ([77, 79, 104, 108, 112], [205, 77, 7, 777, 721]),
    ([77, 80, 108, 136], [207, 79, 9, 589, 637, 7, 635, 1, 82, 116, 118, 791, 251, 971, 947, 103, 113, 60]),
    ([108, 113, 141], [11, 619, 258, 280, 256]),
    ([77, 80, 108], [83, 3, 7, 264, 1, 9, 807, 80, 639, 250, 189]),
    ([14, 112], [213, 85, 15, 729, 737, 877, 96, 111, 813, 72, 953, 92, 70, 797]),
    ([76, 80, 112], [215, 87, 17, 56, 1, 731, 723, 957, 60, 176, 949]),
    ([80, 108], [217, 89, 19, 5, 1, 7, 258, 13, 256, 116, 647, 118, 645, 801, 236, 637, 261, 723]),
    ([39, 55, 59, 80, 113], [219, 91, 21, 115, 167, 118, 959, 803, 983]),
    ([55, 58, 80], [60, 3, 137]),
    ([55, 80, 113], [223, 95, 25, 1, 3, 171, 118, 267, 807]),
    ([113, 114, 140], [116, 142, 140]),
    ([80, 113], [227, 99, 29, 3, 9, 41, 258, 56, 663, 232, 25, 1, 118, 811, 271, 815]),
    ([59, 80], [229, 101, 31, 1, 11, 13, 507, 745, 232, 15, 327, 553, 803, 230, 667]),
    ([80], [231, 103, 33, 1, 3, 13, 747, 232, 227, 819, 92, 815]),
    ([77, 105, 129, 141], [31, 80, 250, 211]),
    ([39, 58, 67], [235, 37, 3, 473, 823, 587, 232, 469, 84, 31, 1, 59, 56, 213, 226, 250]),
    ([58, 79, 84, 100], [39, 5, 589, 86, 215, 84, 250]),
    ([58, 76, 90], [239, 111, 41, 7, 63, 56, 118, 226, 1, 235, 92, 13, 29, 116, 337, 233, 227, 231]),
    ([77, 113, 114], [9, 15, 31, 116, 39, 339, 80, 235, 231, 233]),
    ([39, 58], [243, 115, 45, 11, 7, 827, 118, 3, 1, 92, 239, 595, 232, 86, 477, 84, 39, 9]),
    ([39], [245, 117, 13, 1, 803, 31, 143, 985, 1009, 829, 118, 3, 19, 116, 69, 56, 35, 343, 226, 239, 237, 235])]

def WD9 : List (List ℕ) := addAll WD8 WS8

theorem wc8 : chk O0 WD8 WS8 = true := by
  decide +kernel

theorem wcfin : rup O0 WD9 [247, 119, 49, 15, 1, 763, 291, 831, 118, 5, 21, 116, 71, 56, 37, 345, 226, 241, 239, 237] [] = true := by
  decide +kernel

theorem no_walks (p q : ℕ → ℕ) (hp0 : p 0 = 0) (hq0 : q 0 = 1)
    (hp : ∀ i, p (i + 1) ∈ (RingL 6 12).getD (p i) []) (hq : ∀ i, q (i + 1) ∈ (RingL 6 12).getD (q i) [])
    (hd : ∀ i j, p i ≠ q j) : False := by
  let A := Asg (RingL 6 12) p
  have hO : ∀ c ∈ O0, clauseSat A c = true := by
    rw [hO0]; exact cnf_sat _ _ _ p q hp0 hq0 hp hq hd hne0
  have h0 : ∀ c ∈ WD0, clauseSat A c = true := by simp [WD0]
  have h1 := chk_sound A O0 hO _ _ wc0 h0
  have h2 := chk_sound A O0 hO _ _ wc1 h1
  have h3 := chk_sound A O0 hO _ _ wc2 h2
  have h4 := chk_sound A O0 hO _ _ wc3 h3
  have h5 := chk_sound A O0 hO _ _ wc4 h4
  have h6 := chk_sound A O0 hO _ _ wc5 h5
  have h7 := chk_sound A O0 hO _ _ wc6 h6
  have h8 := chk_sound A O0 hO _ _ wc7 h7
  have h9 := chk_sound A O0 hO _ _ wc8 h8
  exact rup_sound A O0 WD9 hO h9 _ [] (by simp) wcfin

end W

end PEqualNP.Outside.L_lib_28369_aux

open PEqualNP.Outside.L_lib_28369_aux in
theorem PEqualNP.Outside.L_lib_28369 : (
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  (¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
       (∀ i : ℕ, (p (i + 1) ∈ (Ring 6 12).getD (p i) [] ∧ q (i + 1) ∈ (Ring 6 12).getD (q i) [])) ∧
       (∀ i j : ℕ, p i ≠ q j))) ∧
  ¬ Der (Cls (Ring 6 12) 0 1) 4 ∅
  ) := by
  intro Der Cls Ring
  refine ⟨?_, ?_⟩
  · rintro ⟨p, q, hp0, hq0, hs, hd⟩
    exact W.no_walks p q hp0 hq0 (fun i => (hs i).1) (fun i => (hs i).2) hd
  · intro hD
    exact notR0 145 15 4 72 5 L hg (by norm_num) (hD (R 145 15 4 L) (ax_sound 145 4 15 L (RingG 6 12) 0 1 1 4 H1 H2 hax)
      (closure 145 15 4 72 5 L hg (allGX 145 15 4 12 72 5 15 L hg (by norm_num) (by norm_num) hch)))
