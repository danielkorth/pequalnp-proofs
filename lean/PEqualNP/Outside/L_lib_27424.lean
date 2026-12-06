import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27424_aux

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

def cnf (n u w : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  [6 * u] :: [6 * w + 2] ::
    (E.flatMap (fun e => [0, 1, 2].map (fun k => [6 * e.1 + 2 * k + 1, 6 * e.2 + 2 * k + 1])) ++
      (List.range n).map (fun v => [6 * v, 6 * v + 2, 6 * v + 4]))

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

def colA (col : ℕ → Fin 3) (x : ℕ) : Bool := (col (x / 3)).val == x % 3

theorem lt_pos (col : ℕ → Fin 3) (v k : ℕ) (hk : k < 3) :
    litTrue (colA col) (6 * v + 2 * k) = ((col v).val == k) := by
  unfold litTrue colA
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : (6 * v + 2 * k) % 2 = 0)), show (6 * v + 2 * k) / 2 / 3 = v by omega, show (6 * v + 2 * k) / 2 % 3 = k by omega]

theorem cnf_sat (col : ℕ → Fin 3) (n u w : ℕ) (E : List (ℕ × ℕ)) (hp : ∀ e ∈ E, col e.1 ≠ col e.2)
    (hu : col u = 0) (hw : col w = 1) : ∀ c ∈ cnf n u w E, clauseSat (colA col) c = true := by
  intro c hc
  unfold cnf at hc
  rcases List.mem_cons.1 hc with hc | hc
  · subst hc
    have h := lt_pos col u 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h
    simp [clauseSat, h, hu]
  rcases List.mem_cons.1 hc with hc | hc
  · subst hc
    have h := lt_pos col w 1 (by omega)
    simp only [Nat.mul_one] at h
    simp [clauseSat, h, hw]
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    have hne := hp e he
    have hne' : (col e.1).val ≠ (col e.2).val := fun h => hne (Fin.ext h)
    have k3 : k < 3 := by simp at hk; omega
    have e0 : (6 * e.1 + 2 * k + 1) % 2 ≠ 0 := by omega
    have e1 : (6 * e.2 + 2 * k + 1) % 2 ≠ 0 := by omega
    have d0 : (6 * e.1 + 2 * k + 1) / 2 / 3 = e.1 := by omega
    have d1 : (6 * e.2 + 2 * k + 1) / 2 / 3 = e.2 := by omega
    have m0 : (6 * e.1 + 2 * k + 1) / 2 % 3 = k := by omega
    have m1 : (6 * e.2 + 2 * k + 1) / 2 % 3 = k := by omega
    simp only [clauseSat, List.any_cons, List.any_nil, litTrue, colA, e0, e1, d0, d1, m0, m1,
      ite_false, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    omega
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
    have h3 := (col v).isLt
    have e0 : (6 * v) % 2 = 0 := by omega
    have e1 : (6 * v + 2) % 2 = 0 := by omega
    have e2 : (6 * v + 4) % 2 = 0 := by omega
    have d0 : 6 * v / 2 / 3 = v := by omega
    have d1 : (6 * v + 2) / 2 / 3 = v := by omega
    have d2 : (6 * v + 4) / 2 / 3 = v := by omega
    have m0 : 6 * v / 2 % 3 = 0 := by omega
    have m1 : (6 * v + 2) / 2 % 3 = 1 := by omega
    have m2 : (6 * v + 4) / 2 % 3 = 2 := by omega
    simp only [clauseSat, List.any_cons, List.any_nil, litTrue, colA, e0, e1, e2, d0, d1, d2, m0, m1, m2,
      ite_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
    omega

def perm (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem perm_inj : ∀ a b x y : Fin 3, a ≠ b → x ≠ y → perm a b x ≠ perm a b y := by
  unfold perm; decide

def E0 : List (ℕ × ℕ) := [(0, 3), (0, 9), (0, 11), (0, 25), (1, 14), (1, 18), (1, 22), (1, 23), (2, 17), (2, 19), (2, 21), (2, 24), (3, 27), (3, 29), (4, 21), (4, 22), (4, 23), (4, 24), (5, 20), (5, 29), (5, 30), (6, 8), (6, 17), (6, 19), (6, 22), (6, 34), (7, 10), (7, 13), (7, 16), (7, 31), (8, 12), (8, 26), (8, 28), (8, 32), (9, 12), (9, 29), (10, 29), (10, 33), (11, 18), (11, 23), (11, 27), (12, 25), (12, 34), (13, 19), (13, 24), (13, 33), (14, 20), (14, 29), (15, 29), (15, 30), (15, 33), (16, 27), (16, 29), (17, 29), (18, 20), (18, 25), (19, 32), (20, 26), (20, 28), (21, 29), (22, 29), (23, 31), (24, 31), (25, 28), (27, 31), (28, 30), (29, 34), (30, 32), (32, 33)]

def O0 : List (List ℕ) := cnf 35 29 22 E0

def D0 : List (List ℕ) := []

def S0 : List (List ℕ × List ℕ) := [
    ([2, 67, 112, 150], [232, 16, 454, 418, 336, 26, 468]),
    ([44, 112, 150, 187], [0, 2, 388, 370, 178, 316, 82, 42, 432, 176, 450, 312, 472, 248, 80, 424, 6, 1, 440, 240, 234, 464, 454, 50, 34, 420]),
    ([16, 29, 146], [0, 110, 92, 466, 358, 460, 70, 66, 422]),
    ([50, 78, 116, 169, 182], [0, 2, 394, 382, 352, 196, 478, 118, 82, 150, 96, 42, 434, 128, 428, 134, 114, 430, 458, 142, 332, 456, 266, 62, 444, 270, 168, 1, 3, 426, 106, 100, 466, 380, 480, 390, 372, 464, 242, 50, 420, 34, 454, 234, 440, 5, 244, 6, 472, 424, 80]),
    ([78, 112, 149, 150, 188], [380, 272, 480, 444, 5, 168]),
    ([41, 50, 76], [0, 158, 134, 434, 400, 486, 184, 258, 442]),
    ([68, 138, 166, 189], [390, 372, 472, 464, 244, 242, 440]),
    ([3, 50, 78, 116], [0, 2, 18, 12, 6, 316, 214, 82, 150, 96, 436, 424, 212, 80, 3, 430, 142, 456, 266, 62, 444, 270, 168, 9, 426, 106, 100, 466, 1, 380, 480, 388, 178, 472, 432, 312, 176, 450]),
    ([78, 119, 148], [2, 266, 62, 96, 444, 270, 11, 466, 426, 106]),
    ([50, 78, 116, 165, 168], [0, 2, 3, 390, 246, 78, 286, 82, 150, 42, 424, 8, 418, 22, 16, 440, 236, 9, 1, 456, 142, 430, 7, 254, 468, 384, 336, 474, 454, 356, 328, 34, 458, 420, 282, 32, 446]),
    ([2, 71, 154, 168], [0, 2, 236, 20, 286, 42, 418, 22, 468, 384, 336, 474, 454, 356, 328, 34, 458, 420, 282, 32, 446]),
    ([112, 153, 168], [0, 2, 384, 336, 474, 286, 42, 454, 356, 328, 34, 458, 420, 282, 32, 446]),
    ([44, 78, 148, 187], [376, 178, 466, 432, 270, 170, 444]),
    ([67, 78, 148, 164], [0, 2, 244, 238, 472, 316, 96, 392, 314, 450, 174, 1, 480, 378, 372, 466, 464, 106, 104, 426]),
    ([110, 112, 154, 168], [454, 5, 468, 334]),
    ([50, 78, 116, 148, 168], [0, 2, 11, 15, 3, 13, 456, 316, 150, 96, 42, 142, 430, 19, 254, 9, 440, 240, 234, 1, 38, 420, 46, 464, 374, 104, 426, 106, 466, 378, 480, 5, 388, 174, 472, 450, 314]),
    ([16, 41, 116], [0, 146, 140, 456, 322, 452, 58, 54, 422]),
    ([2, 76, 151], [0, 250, 22, 214, 442, 418, 210, 14, 436]),
    ([50, 78, 116, 182], [2, 21, 29, 5, 150, 96, 42, 110, 74, 426, 3, 100, 430, 130, 434, 200, 188, 474, 1, 384, 468, 338, 27, 35, 372, 464, 242, 50, 440, 420, 234, 34, 454]),
    ([78, 182, 195], [342, 204, 1]),
    ([2, 67, 78, 148], [0, 13, 16, 82, 78, 418, 424, 8]),
    ([69, 78, 148, 154, 168], [0, 2, 246, 240, 234, 13, 316, 96, 42, 38, 420, 46, 464, 374, 104, 426, 106, 466, 378, 480, 17, 388, 174, 472, 450, 314]),
    ([71, 74, 154, 168], [0, 23, 236, 21, 214, 12, 468, 436, 250, 212, 442]),
    ([78, 116, 118, 168, 182], [0, 2, 9, 456, 214, 150, 198, 186, 142, 430, 474, 13, 386, 74, 1, 3, 440, 5, 24, 12, 468, 436, 250, 212, 442]),
    ([50, 52, 76], [2, 37, 434, 150, 430, 130]),
    ([3, 52, 168], [0, 24, 12, 214, 436, 212, 1, 198, 186, 474, 442, 386, 250, 468]),
    ([51, 66, 78, 148, 168], [198, 186, 474, 386, 7, 9, 440]),
    ([182, 199], [412, 274, 15, 482, 410, 344, 206, 478, 394, 3, 7, 264, 444, 272, 13, 1, 5, 254, 11, 33, 440]),
    ([49, 182, 196], [2, 202, 130, 482, 150, 430, 17, 342, 146, 262, 456]),
    ([3, 144, 164, 190], [0, 2, 18, 6, 82, 96, 424, 80, 472, 388, 480, 45, 378, 100, 466, 426, 110]),
    ([2, 44, 53, 68, 138, 168, 190], [200, 188, 474, 25, 384, 468, 338, 57, 59, 480, 440, 47, 248]),
    ([2, 44, 68, 138, 168, 182, 190, 196], [1, 5, 434, 204, 198, 482, 474, 406, 398, 478]),
    ([2, 44, 68, 138, 182, 190, 196], [0, 1, 118, 394, 382, 352, 478, 128, 428, 114, 458, 332, 61, 63, 480, 440, 51, 248]),
    ([124, 169, 182], [0, 394, 352, 478, 118, 458, 128, 428, 114]),
    ([51, 168, 182, 196], [204, 198, 474, 482, 398, 406, 478]),
    ([2, 113, 182, 196], [338, 332, 3, 13, 1, 434, 200, 188, 474, 35, 384, 468]),
    ([2, 144, 182, 189, 190, 196], [2, 1, 378, 372, 180, 96, 42, 466, 110, 426, 100, 7, 464, 234, 50, 454, 420, 34]),
    ([44, 79, 182, 196], [0, 268, 166, 316, 432, 182, 176, 450, 312, 15, 1, 3, 480, 71, 370, 39, 382, 9, 254, 45, 234]),
    ([93], [0, 2, 306, 300, 220, 96, 21, 484, 416, 278, 230, 438, 162, 1, 37, 444, 482, 264, 340, 39, 456, 7, 59, 9, 382, 380, 110, 332, 67, 426, 390, 106, 17, 3]),
    ([94], [0, 1, 448, 292]),
    ([185], [1, 302]),
    ([203], [3, 308]),
    ([43, 52, 80, 168, 190], [166, 33, 444, 272, 43, 31, 35, 254, 41, 63, 440]),
    ([52, 155, 168], [386, 254, 474, 37, 198]),
    ([2, 70, 165], [0, 246, 78, 82, 440, 424, 16, 8, 418]),
    ([46, 52, 80, 167, 168], [0, 392, 314, 5, 316, 450, 432, 174]),
    ([182], [0, 2, 11, 9, 37, 478, 220, 42, 484, 406, 394, 414, 276, 228, 482, 438, 206, 164, 1, 5, 41, 71, 3, 472, 388, 244, 440, 240, 234, 63, 38, 420, 46, 464, 374, 7, 480, 432, 180]),
    ([33], [1, 126]),
    ([171], [3, 396]),
    ([195], [5, 408]),
    ([34], [0, 5, 428, 118]),
    ([125], [1, 116]),
    ([44, 80, 168, 190], [0, 21, 7, 474, 220, 200, 19, 432, 170, 164, 444, 438, 274, 228, 484]),
    ([81, 144], [2, 23, 7, 276, 270, 264, 466, 150, 484, 74, 412, 73, 482, 430, 344, 142, 456]),
    ([45, 164, 190], [0, 180, 174, 480, 316, 450, 388, 314, 472]),
    ([81, 168], [2, 13, 3, 264, 474, 96, 268, 106, 200, 426, 59, 110, 69, 57, 79]),
    ([168, 190], [15, 1, 7, 474, 3, 386, 200, 61, 23, 91]),
    ([2, 154, 168], [2, 93, 1, 42, 25, 392, 374, 472, 244, 440, 240, 234, 464, 85, 46, 38, 420]),
    ([168], [19, 474, 386, 200, 1, 65]),
    ([121], [1, 352])]

def D1 : List (List ℕ) := addAll D0 S0

theorem c0 : chk O0 D0 S0 = true := by
  decide +kernel

def S1 : List (List ℕ × List ℕ) := [
    ([151], [3, 382]),
    ([122], [19, 3, 458]),
    ([87], [1, 282]),
    ([111], [3, 330]),
    ([88], [0, 3, 446, 286]),
    ([11], [1, 32]),
    ([6], [2, 1, 420, 42]),
    ([109], [1, 34]),
    ([139], [3, 46]),
    ([112], [11, 3, 454]),
    ([71], [1, 236]),
    ([155], [3, 338]),
    ([152], [23, 1, 468]),
    ([3], [1, 24]),
    ([165], [7, 1, 59]),
    ([191], [13, 9, 1, 392, 374, 464, 472, 240, 244, 440]),
    ([45], [3, 1, 43]),
    ([79], [0, 71, 1, 274, 166, 220, 484, 432, 228, 164, 438]),
    ([148], [2, 19, 15, 9, 5, 3, 1, 115, 131, 96, 440, 480, 240, 378, 464, 466, 104, 106, 426]),
    ([29], [1, 110]),
    ([83], [3, 272]),
    ([24], [2, 3, 426, 96]),
    ([80], [9, 3, 444]),
    ([145], [3, 106])]

def D2 : List (List ℕ) := addAll D1 S1

theorem c1 : chk O0 D1 S1 = true := by
  decide +kernel

theorem cfin : rup O0 D2 [3, 1, 61] [] = true := by
  decide +kernel

theorem no_col (col : ℕ → Fin 3) (hp : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have huw : col 29 ≠ col 22 := by
    have := hp (22, 29) (by decide +kernel)
    exact Ne.symm this
  let pc : ℕ → Fin 3 := fun x => perm (col 29) (col 22) (col x)
  have hp2 : ∀ e ∈ E0, pc e.1 ≠ pc e.2 := fun e he => perm_inj _ _ _ _ huw (hp e he)
  have hu : pc 29 = 0 := by simp [pc, perm]
  have hw : pc 22 = 1 := by simp [pc, perm, Ne.symm huw]
  let A := colA pc
  have hO : ∀ c ∈ O0, clauseSat A c = true := cnf_sat pc 35 29 22 E0 hp2 hu hw
  have h0 : ∀ c ∈ D0, clauseSat A c = true := by simp [D0]
  have h1 := chk_sound A O0 hO _ _ c0 h0
  have h2 := chk_sound A O0 hO _ _ c1 h1
  exact rup_sound A O0 D2 hO h2 _ [] (by simp) cfin

end PEqualNP.Outside.L_lib_27424_aux

open PEqualNP.Outside.L_lib_27424_aux in
theorem PEqualNP.Outside.L_lib_27424 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 9), (0, 11), (0, 25), (1, 14), (1, 18), (1, 22), (1, 23), (2, 17), (2, 19), (2, 21), (2, 24), (3, 27), (3, 29), (4, 21), (4, 22), (4, 23), (4, 24), (5, 20), (5, 29), (5, 30), (6, 8), (6, 17), (6, 19), (6, 22), (6, 34), (7, 10), (7, 13), (7, 16), (7, 31), (8, 12), (8, 26), (8, 28), (8, 32), (9, 12), (9, 29), (10, 29), (10, 33), (11, 18), (11, 23), (11, 27), (12, 25), (12, 34), (13, 19), (13, 24), (13, 33), (14, 20), (14, 29), (15, 29), (15, 30), (15, 33), (16, 27), (16, 29), (17, 29), (18, 20), (18, 25), (19, 32), (20, 26), (20, 28), (21, 29), (22, 29), (23, 31), (24, 31), (25, 28), (27, 31), (28, 30), (29, 34), (30, 32), (32, 33)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact no_col col h
