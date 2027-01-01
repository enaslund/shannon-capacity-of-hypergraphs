module

public import Z4ThreeTerm.Families

/-!
# Separating codes for the auxiliary letters

A pair of words must have a good difference somewhere. A four-bit slot
can be paired with a six-bit slot from a different class. The bundle
construction accounts for all slots on a single rank.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## The auxiliary alphabets -/

inductive Kind where
  | off | four | six | eight | duo | mix
  deriving DecidableEq, Inhabited

def Kind.count : Kind → ℕ
  | off => 1
  | four => 16
  | six => 64
  | eight => 256
  | duo => 4096
  | mix => 1024

def Kind.mask : Kind → ℕ
  | off | duo | mix => 0
  | four => 0x177e
  | six => 0x177f7fff7ffffffe
  | eight => 0x177f7fff7fffffff7fffffffffffffff7ffffffffffffffffffffffffffffffe

def marked (k : Kind) (x : ℕ) : Bool :=
  if k == .duo then Kind.six.mask.testBit (x % 64) ||
    (x % 64 == 0 && Kind.six.mask.testBit (x / 64))
  else if k == .mix then Kind.six.mask.testBit (x % 64) || Kind.four.mask.testBit (x / 64)
  else k.mask.testBit x

def good (k : Kind) (a b : ℕ) := marked k (a ^^^ b)

def demand (k : Kind) : Prop := k = .six ∨ k = .duo

/-- A product of these factors below one guarantees enough four-bit
partners for all six-bit slots, counting a double slot twice. -/
noncomputable def tilt : Kind → ℝ
  | .off | .mix => 1
  | .four => 4 / 5
  | .duo => 25 / 16
  | _ => 5 / 4

structure Prices where
  g : ℝ
  h : ℝ
  k : ℝ
  y : ℝ
  pg : 0 < g
  ph : 0 < h
  pk : 0 < k
  sh : g * h ≤ 112
  sk : k ≤ 93
  py : 0 < y
  sy : y ≤ h * h

def Prices.value (p : Prices) : Kind → ℝ
  | .off => 1
  | .four => p.g
  | .six => p.h
  | .eight => p.k
  | .duo => p.y
  | .mix => 112

theorem Prices.pos (p : Prices) (k : Kind) : 0 < p.value k := by
  cases k
  · exact one_pos
  · exact p.pg
  · exact p.ph
  · exact p.pk
  · exact p.py
  · norm_num [value]

theorem tilt_pos (k : Kind) : 0 < tilt k := by cases k <;> norm_num [tilt]

/-- Codes for an individual alphabet. -/
structure Raw (k : Kind) (n : ℕ) where
  Key : Type
  [fin : Fintype Key]
  val : Key → Fin n → ℕ
  bound : ∀ x j, val x j < k.count
  sep : ∀ x y, x ≠ y → ∃ j, good k (val x j) (val y j)

attribute [instance] Raw.fin

structure Aux (P : Prices) where
  supply : ∃ n : ℕ, 0 < n ∧ ∃ C : Raw .four n, P.g ^ n ≤ (Fintype.card C.Key : ℝ)
  paired : Fin 112 → ℕ × ℕ
  paired_ok : ∀ i, (paired i).1 < Kind.four.count ∧ (paired i).2 < Kind.six.count
  paired_sep : ∀ i j, i ≠ j →
    good .four (paired i).1 (paired j).1 ∨ good .six (paired i).2 (paired j).2
  large : Fin 93 → ℕ
  large_ok : ∀ i, large i < Kind.eight.count
  large_sep : ∀ i j, i ≠ j → good .eight (large i) (large j)

/-! ## Prefix patterns and their free positions -/

/-- A code with n active symbols. The extra values of val, beyond n,
are ignored. This representation makes it convenient to prepend words. -/
structure Stream (n : ℕ) where
  Key : Type
  [fin : Fintype Key]
  val : Key → ℕ → ℕ
  ok : ∀ x i, val x i < 16
  sep : ∀ x y, x ≠ y → ∃ j < n, good .four (val x j) (val y j)

attribute [instance] Stream.fin

def Stream.empty (n : ℕ) : Stream n where
  Key := Unit
  val _ _ := 0
  ok _ _ := by decide
  sep x y ne := (ne (Subsingleton.elim x y)).elim

def Stream.finish {n : ℕ} (S : Stream n) : Raw .four n where
  Key := S.Key
  val x i := S.val x i.val
  bound x i := S.ok x i.val
  sep x y ne := by
    obtain ⟨j, hj, v⟩ := S.sep x y ne
    exact ⟨⟨j, hj⟩, v⟩

/-- Each pattern writes w letters, copying h of them from a shorter codeword. -/
structure Template where
  w : ℕ
  n : ℕ
  pos : 0 < w
  holes : Fin n → ℕ
  smaller : ∀ i, holes i < w
  write : Fin n → (ℕ → ℕ) → ℕ → ℕ
  allowed : ∀ i x, (∀ j, x j < 16) → ∀ j, write i x j < 16
  apart : ∀ i k x y, i ≠ k → ∃ j < w, good .four (write i x j) (write k y j)
  same : ∀ i x y a, a < holes i → good .four (x a) (y a) →
    ∃ j < w, good .four (write i x j) (write i y j)

namespace Template
variable (T : Template) {m : ℕ} (C : ∀ i, Stream (T.holes i + m))

abbrev Word := (i : Fin T.n) × (C i).Key

def put (x : T.Word C) (j : ℕ) :=
  let z := (C x.1).val x.2
  if j < T.w then T.write x.1 z j else z (j - T.w + T.holes x.1)

theorem valid (x : T.Word C) (j : ℕ) : T.put C x j < 16 := by
  unfold put
  dsimp only
  split
  · exact T.allowed x.1 _ ((C x.1).ok x.2) _
  · exact (C x.1).ok x.2 _

theorem separates (x y : T.Word C) (h : x ≠ y) :
    ∃ j < T.w + m, good .four (T.put C x j) (T.put C y j) := by
  by_cases eq : x.1 = y.1
  · rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    change a = b at eq
    subst b
    have ne : x ≠ y := fun r => h (by cases r; rfl)
    obtain ⟨t, ht, u⟩ := (C a).sep x y ne
    by_cases p : t < T.holes a
    · obtain ⟨j, hj, v⟩ := T.same a _ _ t p u
      exact ⟨j, by omega, by simpa [put, hj] using v⟩
    · let j := T.w + (t - T.holes a)
      have j0 : ¬ j < T.w := by omega
      have jt : j - T.w + T.holes a = t := by omega
      exact ⟨j, by omega, by simpa [put, j0, jt] using u⟩
  · obtain ⟨j, hj, v⟩ := T.apart _ _ ((C x.1).val x.2) ((C y.1).val y.2) eq
    exact ⟨j, by omega, by simpa [put, hj] using v⟩

def prepend : Stream (T.w + m) where
  Key := T.Word C
  val := T.put C
  ok := T.valid C
  sep := T.separates C

noncomputable def mass (g : ℝ) := ∑ i, g ^ (T.holes i)

theorem cost {g b u : ℝ} (h : ∀ a,
    b * g ^ (T.holes a) ≤ u * (Fintype.card (C a).Key : ℝ)) :
    b * T.mass g ≤ u * (Fintype.card (T.prepend C).Key : ℝ) := by
  change _ ≤ u * (Fintype.card (T.Word C) : ℝ)
  rw [mass, Fintype.card_sigma, Nat.cast_sum, mul_sum, mul_sum]
  exact sum_le_sum fun a _ => h a

end Template

/-! ## A lower bound on the capacity of the four-bit alphabet -/

namespace Template

variable (T : Template) {g r : ℝ}

/-- A factor r of surplus in the recursion pays at least once every w steps.
The short final word costs only a constant factor. -/
theorem supply (pos : 0 < g) (hr : 1 < r) (gain : g ^ T.w * r ≤ T.mass g) (n : ℕ) :
    ∃ C : Stream n, g ^ n * r ^ (n / T.w) ≤
      (g + 1) ^ T.w * (Fintype.card C.Key : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < T.w
    · refine ⟨Stream.empty n, ?_⟩
      change _ ≤ _ * (Fintype.card Unit : ℝ)
      rw [Nat.div_eq_of_lt sm, pow_zero, Fintype.card_unit, Nat.cast_one, mul_one, mul_one]
      exact (pow_le_pow_left₀ pos.le (by linarith : g ≤ g + 1) n).trans
        (pow_le_pow_right₀ (by linarith) sm.le)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sm)
    choose C bound using fun i => ih (T.holes i + m)
      (Nat.add_lt_add_right (T.smaller i) m)
    refine ⟨T.prepend C, ?_⟩
    have d : (T.w + m) / T.w = m / T.w + 1 := by
      rw [Nat.add_comm T.w, Nat.add_div_right _ T.pos]
    calc
      _ = (g ^ m * r ^ (m / T.w)) * (g ^ T.w * r) := by rw [d, pow_succ, pow_add]; ring
      _ ≤ (g ^ m * r ^ (m / T.w)) * T.mass g :=
        mul_le_mul_of_nonneg_left gain (by positivity)
      _ ≤ _ := T.cost C fun i => by
        rw [mul_right_comm, ← pow_add, add_comm m]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le
          (Nat.div_le_div_right (Nat.le_add_left _ _))) (by positivity)).trans (bound i)

theorem realize (pos : 0 < g) (h : g ^ T.w < T.mass g) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : Raw .four n, g ^ n ≤ (Fintype.card C.Key : ℝ) := by
  let r := T.mass g / g ^ T.w
  have hr : 1 < r := (one_lt_div (by positivity)).mpr h
  have gain : g ^ T.w * r ≤ T.mass g := by
    unfold r
    rw [mul_div_cancel₀ _ (pow_ne_zero _ pos.ne')]
  obtain ⟨m, b⟩ := pow_unbounded_of_one_lt ((g + 1) ^ T.w) hr
  have h2 : 1 ≤ (g + 1) ^ T.w := one_le_pow₀ (by linarith)
  have pm : 0 < m := Nat.pos_of_ne_zero fun z => h2.not_gt (by simpa only [z, pow_zero] using b)
  obtain ⟨C, bc⟩ := T.supply pos hr gain (m * T.w)
  refine ⟨m * T.w, Nat.mul_pos pm T.pos, C.finish, ?_⟩
  rw [Nat.mul_div_cancel _ T.pos, mul_comm (g ^ _)] at bc
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b.le (by positivity)).trans bc)
    (by positivity)

end Template

/-! ## Packing a mixture of alphabets -/

variable {L : ℕ} {I : Type} {P : Prices} {k : I → Kind} {s : Finset I}

structure Bundle (L : ℕ) (P : Prices) (k : I → Kind) (s : Finset I) where
  Key : Type
  [fin : Fintype Key]
  letter : Key → I → Fin L → ℕ
  ok : ∀ x i j, letter x i j < (k i).count
  sep : ∀ x y, x ≠ y → ∃ i ∈ s, ∃ j, good (k i) (letter x i j) (letter y i j)
  size : (∏ i ∈ s, P.value (k i)) ^ L ≤ (Fintype.card Key : ℝ)

attribute [instance] Bundle.fin

theorem Kind.pos (k : Kind) : 0 < k.count := by cases k <;> decide

namespace Bundle

def empty (P : Prices) (k : I → Kind) : Bundle L P k ∅ where
  Key := Unit
  letter _ _ _ := 0
  ok _ i _ := (k i).pos
  sep _ _ h := False.elim (h rfl)
  size := by simp

variable [DecidableEq I]

def skip (C : Bundle L P k s) (i : I) (e : k i = .off) (hx : i ∉ s) :
    Bundle L P k (insert i s) where
  Key := C.Key
  letter := C.letter
  ok := C.ok
  sep x y h := by
    obtain ⟨p, hm, u⟩ := C.sep x y h
    exact ⟨p, mem_insert_of_mem hm, u⟩
  size := by simpa only [prod_insert hx, e, Prices.value, one_mul] using C.size

def add (C : Bundle L P k s) {u : Kind} (a : Raw u L)
    (ha : P.value u ^ L ≤ (Fintype.card a.Key : ℝ))
    (i : I) (e : k i = u) (hx : i ∉ s) :
    Bundle L P k (insert i s) where
  Key := a.Key × C.Key
  letter x l j := if l = i then a.val x.1 j else C.letter x.2 l j
  ok x l j := by
    by_cases h : l = i
    · rw [ite_eq_left h, h, e]
      exact a.bound _ _
    · rw [ite_eq_right h]
      exact C.ok _ _ _
  sep x y h := by
    by_cases he : x.1 = y.1
    · obtain ⟨p, hp, j, t⟩ := C.sep x.2 y.2 (fun u => h (Prod.ext he u))
      have ne : p ≠ i := ne_of_mem_of_not_mem hp hx
      exact ⟨p, mem_insert_of_mem hp, j, by simpa only [ite_eq_right ne] using t⟩
    · obtain ⟨j, hj⟩ := a.sep x.1 y.1 he
      exact ⟨i, mem_insert_self _ _, j, by simpa only [ite_true, eq_self, e] using hj⟩
  size := by
    rw [prod_insert hx, e, mul_pow, Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul ha
      C.size (pow_nonneg (prod_nonneg fun _ _ => (P.pos _).le) _) (by positivity)

def both (C : Bundle L P k s) (a : Aux P) (i l : I)
    (ei : k i = .four) (el : k l = .six) (hi : i ∉ s) (hl : l ∉ s) (ne : i ≠ l) :
    Bundle L P k (insert i (insert l s)) where
  Key := (Fin L → Fin 112) × C.Key
  letter x p j := if p = i then (a.paired (x.1 j)).1
    else if p = l then (a.paired (x.1 j)).2 else C.letter x.2 p j
  ok x p j := by
    by_cases h : p = i
    · rw [ite_eq_left h, h, ei]
      exact (a.paired_ok _).1
    rw [ite_eq_right h]
    by_cases t : p = l
    · rw [ite_eq_left t, t, el]
      exact (a.paired_ok _).2
    · rw [ite_eq_right t]
      exact C.ok _ _ _
  sep x y h := by
    by_cases he : x.1 = y.1
    · obtain ⟨p, hp, j, t⟩ := C.sep x.2 y.2 (fun u => h (Prod.ext he u))
      have n1 := ne_of_mem_of_not_mem hp hi
      have n2 := ne_of_mem_of_not_mem hp hl
      exact ⟨p, mem_insert_of_mem (mem_insert_of_mem hp), j, by
        simpa only [ite_eq_right n1, ite_eq_right n2] using t⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    rcases a.paired_sep _ _ hj with he | he
    · exact ⟨i, mem_insert_self _ _, j, by simpa only [ite_true, eq_self, ei] using he⟩
    · exact ⟨l, mem_insert_of_mem (mem_insert_self _ _), j, by
        simpa only [ite_eq_right ne.symm, ite_true, eq_self, el] using he⟩
  size := by
    have b : i ∉ insert l s := by simp [ne, hi]
    rw [prod_insert b, prod_insert hl, ei, ← mul_assoc, mul_pow,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h : P.value .four * P.value (k l) ≤ (↑(112 : ℕ) : ℝ) :=
      by simpa [el, Prices.value] using P.sh
    apply mul_le_mul (pow_le_pow_left₀ (mul_pos (P.pos _) (P.pos _)).le h _) C.size
    · exact pow_nonneg (prod_nonneg fun _ _ => (P.pos _).le) _
    · positivity

def twin (x y : ℕ) := x + 64 * y

theorem twin_good {a b c d : ℕ} (ha : a < Kind.six.count)
    (hb : b < Kind.six.count) :
    good .duo (twin a c) (twin b d) ↔ good .six a b ∨ a = b ∧ good .six c d := by
  change ((Kind.six.mask.testBit ((twin a c ^^^ twin b d) % 2 ^ 6)) ||
    ((twin a c ^^^ twin b d) % 2 ^ 6 == 0 &&
      Kind.six.mask.testBit ((twin a c ^^^ twin b d) / 2 ^ 6))) = true ↔
      Kind.six.mask.testBit (a ^^^ b) = true ∨ a = b ∧ Kind.six.mask.testBit (c ^^^ d) = true
  have left {x y : ℕ} (h : x < Kind.six.count) : twin x y % 2 ^ 6 = x := by
    change x < 64 at h
    unfold twin
    omega
  have right {x y : ℕ} (h : x < Kind.six.count) : twin x y / 2 ^ 6 = y := by
    change x < 64 at h
    unfold twin
    omega
  have hzero : a ^^^ b = 0 ↔ a = b := by
    constructor
    · intro t
      have eq := congrArg (fun x => a ^^^ x) t
      simpa [← Nat.xor_assoc] using eq.symm
    · rintro rfl
      exact Nat.xor_self _
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, left ha, left hb, right ha, right hb,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hzero]

def thin (k : I → Kind) (l p : I) := if p = l then Kind.six else k p

/-- Match a four-bit slot with one half of a double slot. The other
half has already been filled by the smaller bundle. -/
def extra (a : Aux P) (i l : I) (C : Bundle L P (thin k l) s)
    (ei : k i = .four) (el : k l = .duo) (hi : i ∉ s) (hl : l ∈ s) :
    Bundle L P k (insert i s) where
  Key := (Fin L → Fin 112) × C.Key
  letter x p j := if p = i then (a.paired (x.1 j)).1
    else if p = l then twin (a.paired (x.1 j)).2 (C.letter x.2 p j) else C.letter x.2 p j
  ok x p j := by
    by_cases h : p = i
    · rw [ite_eq_left h, h, ei]
      exact (a.paired_ok _).1
    rw [ite_eq_right h]
    have hh := C.ok x.2 p j
    by_cases t : p = l
    · rw [ite_eq_left t, t, el]
      simp [thin, t] at hh
      have h2 := (a.paired_ok (x.1 j)).2
      change _ < 64 at hh h2
      change twin _ _ < 4096
      unfold twin
      omega
    · rw [ite_eq_right t]
      simpa only [thin, ite_eq_right t] using hh
  sep x y h := by
    have n := ne_of_mem_of_not_mem hl hi
    by_cases he : x.1 = y.1
    · obtain ⟨p, hp, j, t⟩ := C.sep x.2 y.2 (fun u => h (Prod.ext he u))
      have n1 := ne_of_mem_of_not_mem hp hi
      refine ⟨p, mem_insert_of_mem hp, j, ?_⟩
      rw [ite_eq_right n1, ite_eq_right n1]
      by_cases hp' : p = l
      · subst p
        rw [el, ite_eq_left (rfl : l = l), ite_eq_left (rfl : l = l)]
        apply (twin_good (a.paired_ok _).2 (a.paired_ok _).2).mpr
        right
        refine ⟨by rw [he], ?_⟩
        simpa [thin] using t
      · rw [ite_eq_right hp', ite_eq_right hp']
        simpa [thin, hp'] using t
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    rcases a.paired_sep _ _ hj with he | he
    · exact ⟨i, mem_insert_self _ _, j, by simpa only [ite_true, eq_self, ei] using he⟩
    · refine ⟨l, mem_insert_of_mem hl, j, ?_⟩
      rw [ite_eq_right n, ite_eq_right n, el, ite_eq_left (rfl : l = l), ite_eq_left (rfl : l = l)]
      exact (twin_good (a.paired_ok _).2 (a.paired_ok _).2).mpr (Or.inl he)
  size := by
    have hs : (∏ j ∈ s.erase l, P.value (k j)) =
        ∏ j ∈ s.erase l, P.value (thin k l j) :=
      prod_congr rfl fun j hj => by simp [thin, (mem_erase.mp hj).1]
    have pr : P.value (k i) * ∏ j ∈ s, P.value (k j) ≤
        (↑(112 : ℕ) : ℝ) * ∏ j ∈ s, P.value (thin k l j) := by
      rw [← insert_erase hl, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _),
        hs, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => (P.pos _).le)
      simp only [thin, eq_self, ite_true, ei, el, Prices.value]
      calc
        P.g * P.y ≤ P.g * (P.h * P.h) := mul_le_mul_of_nonneg_left P.sy P.pg.le
        _ ≤ (↑(112 : ℕ) : ℝ) * P.h := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by simpa using P.sh) P.ph.le
    rw [prod_insert hi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    apply le_trans (pow_le_pow_left₀
      (mul_nonneg (P.pos _).le (prod_nonneg fun _ _ => (P.pos _).le)) pr L)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left C.size (by positivity)

end Bundle

def Aux.wide {p : Prices} (a : Aux p) (L : ℕ) : Raw .eight L where
  Key := Fin L → Fin 93
  val x j := a.large (x j)
  bound x j := a.large_ok _
  sep x y h := by
    obtain ⟨i, ne⟩ := Function.ne_iff.mp h
    exact ⟨i, a.large_sep _ _ ne⟩

def Aux.mixed {p : Prices} (a : Aux p) (L : ℕ) : Raw .mix L where
  Key := Fin L → Fin 112
  val x j := Bundle.twin (a.paired (x j)).2 (a.paired (x j)).1
  bound x j := by
    have h := a.paired_ok (x j)
    change _ < 16 ∧ _ < 64 at h
    change Bundle.twin _ _ < 1024
    unfold Bundle.twin
    omega
  sep x y h := by
    obtain ⟨i, ne⟩ := Function.ne_iff.mp h
    refine ⟨i, ?_⟩
    let r := Bundle.twin (a.paired (x i)).2 (a.paired (x i)).1
    let t := Bundle.twin (a.paired (y i)).2 (a.paired (y i)).1
    have trunc (j : Fin 112) :
        Bundle.twin (a.paired j).2 (a.paired j).1 % 2 ^ 6 = (a.paired j).2 ∧
        Bundle.twin (a.paired j).2 (a.paired j).1 / 2 ^ 6 = (a.paired j).1 := by
      have e : (a.paired j).2 < 64 := (a.paired_ok j).2
      unfold Bundle.twin
      omega
    change (Kind.six.mask.testBit ((r ^^^ t) % 2 ^ 6) ||
      Kind.four.mask.testBit ((r ^^^ t) / 2 ^ 6)) = true
    unfold r t
    rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, (trunc _).1, (trunc _).1,
      (trunc _).2, (trunc _).2, Bool.or_eq_true, or_comm]
    exact a.paired_sep _ _ ne

theorem bundle_exists (P : Prices) (k : I → Kind) (a : Aux P)
    (R : Raw .four L) (hr : P.g ^ L ≤ (Fintype.card R.Key : ℝ)) (s : Finset I)
    (h : (∀ i ∈ s, ¬ demand (k i)) ∨ (∏ i ∈ s, tilt (k i)) < 1) :
    Nonempty (Bundle L P k s) := by
  classical
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases empty : s = ∅
    · rw [empty]
      exact ⟨Bundle.empty _ _⟩
    by_cases h1 : ∀ i ∈ s, ¬ demand (k i)
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨C⟩ := ih (s.erase i) (erase_ssubset hi) k
        (Or.inl fun _ hx => h1 _ (mem_of_mem_erase hx))
      have hh := h1 i hi
      have e : k i = .off ∨ k i = .four ∨ k i = .eight ∨ k i = .mix := by
        cases eq : k i <;> simp [demand, eq] at hh ⊢
      rw [← insert_erase hi]
      rcases e with e | e | e | e
      · exact ⟨C.skip i e (notMem_erase _ _)⟩
      · exact ⟨C.add R hr i e (notMem_erase _ _)⟩
      · refine ⟨C.add (a.wide L) ?_ i e (notMem_erase _ _)⟩
        change P.k ^ L ≤ (Fintype.card (Fin L → Fin 93) : ℝ)
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        exact pow_le_pow_left₀ P.pk.le (by simpa using P.sk) L
      · refine ⟨C.add (a.mixed L) ?_ i e (notMem_erase _ _)⟩
        change (112 : ℝ) ^ L ≤ (Fintype.card (Fin L → Fin 112) : ℝ)
        norm_num [Fintype.card_fun]
    have small := h.resolve_left h1
    push Not at h1
    obtain ⟨l, hl, el⟩ := h1
    have h2 : ∃ i ∈ s, k i = .four := by
      by_contra! t
      apply small.not_ge
      apply one_le_prod₀
      intro i hi
      have p := t i hi
      cases e : k i
      · exact le_rfl
      · exact (p e).elim
      · norm_num [tilt]
      · norm_num [tilt]
      · norm_num [tilt]
      · norm_num [tilt]
    obtain ⟨i, hi, ei⟩ := h2
    have ne : i ≠ l := by
      rintro rfl
      simp [demand, ei] at el
    have hl' := mem_erase.mpr ⟨ne.symm, hl⟩
    rcases el with el | el
    · let u := (s.erase i).erase l
      have eq : insert i (insert l u) = s := by rw [insert_erase hl', insert_erase hi]
      have h3 : (∏ j ∈ u, tilt (k j)) < 1 := by
        rw [← eq, prod_insert (by simp [u, ne]), prod_insert (notMem_erase _ _), ei,
          ← mul_assoc] at small
        have e : tilt .four * tilt (k l) = 1 := by change k l = .six at el; norm_num [tilt, el]
        rwa [e, one_mul] at small
      obtain ⟨C⟩ := ih u ((erase_ssubset hl').trans (erase_ssubset hi)) k (.inr h3)
      rw [← eq]
      exact ⟨C.both a i l ei el (by simp [u]) (by simp [u]) ne⟩
    · have h3 : (∏ j ∈ s.erase i, tilt (Bundle.thin k l j)) < 1 := by
        have hx := notMem_erase l (s.erase i)
        have hs : (∏ j ∈ (s.erase i).erase l, tilt (k j)) =
            ∏ j ∈ (s.erase i).erase l, tilt (Bundle.thin k l j) :=
          prod_congr rfl fun j hj => by simp [Bundle.thin, (mem_erase.mp hj).1]
        rw [← insert_erase hi, prod_insert (notMem_erase _ _), ← insert_erase hl',
          prod_insert hx, ei, el, hs, ← mul_assoc] at small
        rw [← insert_erase hl', prod_insert hx]
        have htilt : tilt (Bundle.thin k l l) = tilt .four * tilt .duo := by
          norm_num [Bundle.thin, tilt]
        rwa [htilt]
      obtain ⟨C⟩ := ih (s.erase i) (erase_ssubset hi) (Bundle.thin k l) (.inr h3)
      rw [← insert_erase hi]
      exact ⟨Bundle.extra a i l C ei el (notMem_erase _ _) hl'⟩

end Z4ThreeTerm.Rec
