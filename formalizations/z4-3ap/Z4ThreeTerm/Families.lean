module

public import Z4ThreeTerm.Digits
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin
public import Init.Data.Nat.Power2.Bitwise

/-!
# Families of words on restricted parity sets

A board specifies a block length and the allowed parities. `Pays A u`
is a uniform lower bound up to a constant factor on powers of the board.
Products, concatenation and padding preserve such bounds.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## Masked letters, progression-free families and rates -/

section
open Filter
open scoped Topology

/-- Work with a parity mask and a high mask. -/
abbrev Letter := ℕ × ℕ

def Hits (x y z : Letter) : Prop :=
  x.1 = z.1 ∧ y.1 = x.1 ^^^ x.2 ^^^ z.2

/-- The restrictions on a single block affect only its parity. -/
structure Board where
  dim : ℕ
  allow : ℕ → Prop

def Board.valid (A : Board) (x : Letter) : Prop :=
  x.1 < 2 ^ A.dim ∧ x.2 < 2 ^ A.dim ∧ A.allow x.1

def Cube (d : ℕ) : Board := ⟨d, fun _ => True⟩
def Grid (A B : Board) : Board :=
  ⟨A.dim + B.dim, fun p => A.allow (p % 2 ^ A.dim) ∧ B.allow (p / 2 ^ A.dim)⟩

/-- A progression-free family on a finite set of positions. -/
structure Family (A : Board) (I : Type) where
  Key : Type
  [fin : Fintype Key]
  word : Key → I → Letter
  inside : ∀ x i, A.valid (word x i)
  sep : ∀ x y z, (∀ j, Hits (word x j) (word y j) (word z j)) → x = z

attribute [instance] Family.fin

variable {A B : Board} {I J : Type} {m n : ℕ} {u v : ℝ}

namespace Family
abbrev size (C : Family A I) := Fintype.card C.Key

def perm (C : Family A I) (e : J ≃ I) : Family A J where
  Key := C.Key
  word x j := C.word x (e j)
  inside _ _ := C.inside _ _
  sep x y z h := C.sep x y z fun i => by simpa using h (e.symm i)

def single (p : Letter) (h : A.valid p) (I : Type) : Family A I where
  Key := Unit
  word _ _ := p
  inside _ _ := h
  sep _ _ _ _ := rfl

def add (C : Family A (Fin m)) (D : Family A (Fin n)) :
    Family A (Fin (m + n)) where
  Key := C.Key × D.Key
  word x := Fin.addCases (C.word x.1) (D.word x.2)
  inside := by
    intro x i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using C.inside x.1 j
    · intro j
      simpa using D.inside x.2 j
  sep := by
    intro x y z h
    exact Prod.ext
      (C.sep _ y.1 _ (fun j => by simpa using h (Fin.castAdd n j)))
      (D.sep _ y.2 _ (fun j => by simpa using h (Fin.natAdd m j)))

theorem copies (C : Family A (Fin m)) (k : ℕ) :
    ∃ D : Family A (Fin (k * m)), D.size = C.size ^ k := by
  let f : Family A (Fin k × Fin m) :=
    { Key := Fin k → C.Key
      word x j := C.word (x j.1) j.2
      inside _ _ := C.inside _ _
      sep x y z h := funext fun i => C.sep (x i) (y i) (z i) fun j => h (i, j) }
  refine ⟨f.perm finProdFinEquiv.symm, ?_⟩
  change Fintype.card (Fin k → C.Key) = _
  rw [Fintype.card_fun, Fintype.card_fin]

end Family

/-- Uniform exponential lower estimate with a fixed multiplicative loss. -/
def Pays (A : Board) (u : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, ∃ C : Family A (Fin n), u ^ n ≤ c * C.size

theorem Pays.mono (h : Pays A u) (hv : 0 ≤ v) (hu : v ≤ u) : Pays A v := by
  obtain ⟨c, hc, r⟩ := h
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨C, hC⟩ := r n
  exact ⟨C, (pow_le_pow_left₀ hv hu _).trans hC⟩

theorem Pays.one (h : A.valid (0, 0)) : Pays A 1 := by
  refine ⟨1, le_rfl, fun n => ⟨Family.single _ h _, ?_⟩⟩
  change _ ≤ _ * (Fintype.card Unit : ℝ)
  simp

/-- Pad multiples of d to obtain the estimate at all lengths. -/
theorem Pays.divide {d : ℕ} (ha : A.valid (0, 0)) (hd : 0 < d)
    (hu : 1 ≤ u) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ m, ∃ C : Family A (Fin (m * d)), (u ^ d) ^ m ≤ c * C.size) : Pays A u := by
  refine ⟨u ^ d * c, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) hc, fun n => ?_⟩
  let m := n / d
  let r := n % d
  have e : n = m * d + r := by
    simpa [m, r, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n d).symm
  obtain ⟨C, hC⟩ := h m
  have claim : ∃ E : Family A (Fin (m * d + r)), u ^ (m * d + r) ≤ u ^ d * c * E.size := by
    refine ⟨C.add (Family.single _ ha _), ?_⟩
    change _ ≤ _ * (Fintype.card (C.Key × Unit) : ℝ)
    rw [Fintype.card_prod, Fintype.card_unit, mul_one, pow_add,
      show u ^ (m * d) = (u ^ d) ^ m by rw [mul_comm m d, pow_mul],
      mul_comm _ (u ^ r), mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hu (Nat.mod_lt n hd).le) hC (by positivity) (by positivity)
  exact e.symm ▸ claim

theorem Pays.block (h : A.valid (0, 0)) (hu : 1 ≤ u)
    {I : Type} [Fintype I] (hi : 0 < Fintype.card I)
    (C : Family A I) (hc : u ^ Fintype.card I ≤ C.size) : Pays A u := by
  apply Pays.divide h hi hu (le_refl 1)
  intro m
  obtain ⟨D, hd⟩ := (C.perm (Fintype.equivFin I).symm).copies m
  refine ⟨D, ?_⟩
  rw [one_mul, hd, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hc _

/-- A strict rate gap absorbs a polynomial loss. -/
theorem absorb {C : ℝ} (hu : 0 < u) (h : u < v) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ k * u ^ n < v ^ n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ k / (v / u) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k ((one_lt_div hu).mpr h)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (C * 2 ^ k)⁻¹ by positivity)),
      eventually_gt_atTop 0] with n hn hm
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hm
  have hv := hu.trans h
  have h1 : (n : ℝ) ^ k * (C * 2 ^ k) < (v / u) ^ n := by
    rw [inv_eq_one_div] at hn
    simpa using (div_lt_div_iff₀ (by positivity) (by positivity)).mp hn
  rw [div_pow, lt_div_iff₀ (by positivity)] at h1
  calc
    _ ≤ C * ((n : ℝ) * 2) ^ k * u ^ n := by gcongr; linarith
    _ = (n : ℝ) ^ k * (C * 2 ^ k) * u ^ n := by rw [mul_pow]; ring
    _ < _ := h1

end

/-! ## Pairing blocks and splitting coordinates -/

open Filter

variable {A B : Board} {n m : ℕ} {I : Type} {u v : ℝ}

def lo (d : ℕ) (x : Letter) : Letter := (x.1 % 2 ^ d, x.2 % 2 ^ d)
def hi (d : ℕ) (x : Letter) : Letter := (x.1 / 2 ^ d, x.2 / 2 ^ d)
def combine (d : ℕ) (x y : Letter) : Letter :=
  (2 ^ d * y.1 + x.1, 2 ^ d * y.2 + x.2)

theorem valid_split {x : Letter} (h : (Grid A B).valid x) :
    A.valid (lo A.dim x) ∧ B.valid (hi A.dim x) := by
  have f {a : ℕ} (ha : a < 2 ^ (Grid A B).dim) : a / 2 ^ A.dim < 2 ^ B.dim := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa only [Grid, pow_add, mul_comm] using ha
  exact ⟨⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), h.2.2.1⟩,
    f h.1, f h.2.1, h.2.2.2⟩

theorem hits_split (d : ℕ) {x y z} (h : Hits x y z) :
    Hits (lo d x) (lo d y) (lo d z) ∧ Hits (hi d x) (hi d y) (hi d z) := by
  simp only [Hits, lo, hi, h.2, ← Nat.xor_div_two_pow, ← Nat.xor_mod_two_pow, h.1, and_self]

theorem hits_join (d : ℕ) {x y z}
    (h : Hits (lo d x) (lo d y) (lo d z))
    (g : Hits (hi d x) (hi d y) (hi d z)) : Hits x y z := by
  have recover (a b : ℕ) (l : a % 2 ^ d = b % 2 ^ d) (r : a / 2 ^ d = b / 2 ^ d) : a = b := by
    have hh := Nat.mod_add_div a (2 ^ d)
    rwa [l, r, Nat.mod_add_div, eq_comm] at hh
  simp only [Hits, lo, ← Nat.xor_mod_two_pow] at h
  simp only [Hits, hi, ← Nat.xor_div_two_pow] at g
  exact ⟨recover _ _ h.1 g.1, recover _ _ h.2 g.2⟩

theorem valid_combine {x y} (h : A.valid x) (g : B.valid y) :
    (Grid A B).valid (combine A.dim x y) ∧
      lo A.dim (combine A.dim x y) = x ∧ hi A.dim (combine A.dim x y) = y := by
  have bnd {a b : ℕ} (ha : a < 2 ^ A.dim) (hb : b < 2 ^ B.dim) :
      2 ^ A.dim * b + a < 2 ^ (Grid A B).dim := by
    have t := Nat.mul_le_mul_left (2 ^ A.dim) hb
    rw [Nat.mul_succ] at t
    change _ < 2 ^ (A.dim + B.dim)
    rw [pow_add]
    omega
  have p : lo A.dim (combine A.dim x y) = x := by
    simp [lo, combine, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2.1]
  have q : hi A.dim (combine A.dim x y) = y := by
    simp [hi, combine, Nat.mul_add_div (by positivity : 0 < 2 ^ A.dim),
      Nat.div_eq_of_lt h.1, Nat.div_eq_of_lt h.2.1]
  refine ⟨⟨bnd h.1 g.1, bnd h.2.1 g.2.1, ?_⟩, p, q⟩
  change A.allow (lo _ _).1 ∧ B.allow (hi A.dim (combine A.dim x y)).1
  rw [p, q]
  exact ⟨h.2.2, g.2.2⟩

def Family.grid (C : Family A I) (D : Family B I) : Family (Grid A B) I where
  Key := C.Key × D.Key
  word x j := combine A.dim (C.word x.1 j) (D.word x.2 j)
  inside x j := (valid_combine (C.inside _ _) (D.inside _ _)).1
  sep := by
    intro x y z he
    have t (j : I) := hits_split A.dim (he j)
    have p (x : C.Key × D.Key) (j : I) :=
      (valid_combine (C.inside x.1 j) (D.inside x.2 j)).2
    exact Prod.ext (C.sep x.1 y.1 z.1 (fun j => by
      simpa only [(p x j).1, (p y j).1, (p z j).1] using (t j).1))
      (D.sep x.2 y.2 z.2 (fun j => by
        simpa only [(p x j).2, (p y j).2, (p z j).2] using (t j).2))

theorem Pays.grid (a : Pays A u) (b : Pays B v)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) : Pays (Grid A B) (u * v) := by
  obtain ⟨c, hc, ca⟩ := a
  obtain ⟨d, hd, cb⟩ := b
  refine ⟨c * d, one_le_mul_of_one_le_of_one_le hc hd, fun n => ?_⟩
  obtain ⟨C, hC⟩ := ca n
  obtain ⟨D, hD⟩ := cb n
  refine ⟨C.grid D, ?_⟩
  change _ ≤ _ * (Fintype.card (C.Key × D.Key) : ℝ)
  rw [Fintype.card_prod, Nat.cast_mul, mul_pow, mul_mul_mul_comm c]
  exact mul_le_mul hC hD (by positivity) (by positivity)

theorem Pays.cube (a : Pays (Cube 1) u) (hu : 0 ≤ u) (m : ℕ) :
    Pays (Cube m) (u ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact Pays.one (by simp [Board.valid, Cube])
  | succ m ih =>
    have h := ih.grid a (by positivity) hu
    rw [pow_succ]
    have e : Grid (Cube m) (Cube 1) = Cube (m + 1) := by simp [Grid, Cube]
    rwa [e] at h

theorem Pays.sqrt (ha : A.valid (0, 0)) (hu : 1 ≤ u) (a : Pays (Grid A A) (u ^ 2)) :
    Pays A u := by
  obtain ⟨c, hc, r⟩ := a
  apply Pays.divide ha (d := 2) (by decide) hu hc
  intro m
  obtain ⟨C, hC⟩ := r m
  let f (x : C.Key) (p : Fin m × Fin 2) :=
    if p.2 = 0 then lo A.dim (C.word x p.1) else hi A.dim (C.word x p.1)
  let D : Family A (Fin m × Fin 2) :=
    { Key := C.Key
      word := f
      inside := by
        intro x p
        dsimp only [f]
        split
        · exact (valid_split (C.inside x p.1)).1
        · exact (valid_split (C.inside x p.1)).2
      sep := by
        intro x y z he
        exact C.sep x y z fun i => hits_join A.dim
          (by simpa [f] using he (i, 0)) (by simpa [f] using he (i, 1)) }
  exact ⟨D.perm finProdFinEquiv.symm, hC⟩

end Z4ThreeTerm.Rec
