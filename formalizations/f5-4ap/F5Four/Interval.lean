module

public import F5Four.Sparse

/-!
# Integer enclosures

The scale for a homogeneous expression of degree k is D^k, where D
is the common denominator of the row probabilities. Arithmetic on
nonnegative intervals is exact until an explicit division. All root
estimates are checked by powering back to integers.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four.Cert
open Finset

structure Box where
  lo : ℕ
  hi : ℕ
  deriving Repr

def exactNat (x : ℕ) : Box := ⟨x, x⟩
def add (x y : Box) : Box := ⟨x.lo+y.lo, x.hi+y.hi⟩
def mul (x y : Box) : Box := ⟨x.lo*y.lo, x.hi*y.hi⟩
def divide (x : Box) (d : ℕ) : Box := ⟨x.lo/d, x.hi/d+1⟩
def lift (k : ℕ) (x : Box) : Box := mul x (exactNat (denom^k))

def accum {ι : Type} (l : List ι) (f : ι → Box) :=
  l.foldr (fun i a => add (f i) a) (exactNat 0)

def Encl (k : ℕ) (x : ℝ) (a : Box) :=
  a.lo ≤ x * (denom : ℝ)^k ∧ x * (denom : ℝ)^k ≤ a.hi

namespace Encl

variable {x y : ℝ} {a b : Box} {j k : ℕ}

lemma zero (k : ℕ) : Encl k 0 (exactNat 0) := by simp [Encl, exactNat]
lemma one (k : ℕ) : Encl k 1 (exactNat (denom^k)) := by simp [Encl, exactNat]

lemma plus (u : Encl j x a) (v : Encl j y b) : Encl j (x+y) (add a b) := by
  unfold Encl add
  simp only [Nat.cast_add, add_mul]
  exact ⟨add_le_add u.1 v.1, add_le_add u.2 v.2⟩

lemma times (u : Encl j x a) (v : Encl k y b) : Encl (j+k) (x*y) (mul a b) := by
  unfold Encl mul
  simp only [Nat.cast_mul, pow_add, mul_mul_mul_comm x y]
  exact ⟨mul_le_mul u.1 v.1 (by positivity) ((Nat.cast_nonneg _).trans u.1),
    mul_le_mul u.2 v.2 ((Nat.cast_nonneg _).trans v.1) (by positivity)⟩

lemma up (u : Encl j x a) (n : ℕ) : Encl (j+n) x (lift n a) := by
  simpa only [mul_one, lift] using u.times (one n)

lemma div (u : Encl j x a) {d : ℕ} (hd : 0 < d) : Encl j (x/d) (divide a d) := by
  have dd : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold Encl divide
  rw [div_mul_eq_mul_div, le_div_iff₀ dd, div_le_iff₀ dd]
  refine ⟨le_trans ?_ u.1, le_trans u.2 ?_⟩
  · exact_mod_cast Nat.div_mul_le_self a.lo d
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a.hi hd).le

lemma sum {ι : Type} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (f : ι → ℝ) (g : ι → Box) (u : ∀ i ∈ l, Encl j (f i) (g i)) :
    Encl j (∑ i ∈ l.toFinset, f i) (accum l g) := by
  induction l with
  | nil => simpa [accum] using zero j
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, sum_insert (by simpa using hl.1)]
    exact (u i (by simp)).plus (ih hl.2 fun k h => u k (List.mem_cons_of_mem i h))

end Encl

/-- The fractions at which the pressure is evaluated. -/
structure Node where
  a : ℕ
  b : ℕ
  pos : 0 < b

def Node.p (q : Node) : ℝ := q.a / (q.b : ℝ)

def leftPoint : Node := ⟨43, 56, by decide⟩
def centerPoint : Node := ⟨10, 13, by decide⟩
def rightPoint : Node := ⟨47, 61, by decide⟩

/-- Find the next bit of an approximate root by bisection. -/
def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k+1, x, h => bisect test k (if test (x+h) then x+h else x) (h/2)

def newton (d m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let y := ((d-1)*x + m/x^(d-1))/d
    if y < x then newton d m k y else x

/-- Speed heuristic only. A poor guess gives a wide, still valid interval. -/
def rootGuess (d m : ℕ) :=
  let l := 1 <<< bisect (fun x => 2^(d*x) ≤ m) 6 0 32
  let z := bisect (fun x => x^d ≤ m) 7 l (l/2)
  newton d m 6 (z + l/128 + 1)

def checked (d m : ℕ) : Box :=
  let r := rootGuess d m
  if r^d ≤ m ∧ m < (r+1)^d then ⟨r, r+1⟩ else ⟨0, m+1⟩

lemma checked_spec (d m : ℕ) (h : 0 < d) :
    (checked d m).lo ^ d ≤ m ∧ m + 1 ≤ (checked d m).hi ^ d := by
  unfold checked
  dsimp only
  split
  · exact ‹_›
  exact ⟨by simp [zero_pow h.ne'], Nat.le_self_pow h.ne' _⟩

/-- Evaluate the input first, so equal numerators from different plane
points share a single root computation in kernel reduction. -/
def byNat (x : ℕ) (f : ℕ → Box) : Box :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] lemma byNat_apply (x : ℕ) (f : ℕ → Box) : byNat x f = f x := by
  cases x <;> rfl

def power (q : Node) (x y : ℕ) :=
  byNat x fun n => checked q.b (n ^ q.a * denom ^ q.b / y ^ q.a)

theorem power_encl (q : Node) (x y : ℕ) (hy : 0 < y) :
    Encl 1 (((x : ℝ)/y)^q.p) (power q x y) := by
  rw [power, byNat_apply]
  let m := x^q.a * denom^q.b / y^q.a
  have e : (((x : ℝ)/y)^q.p * (denom : ℝ)^1)^q.b =
      ((x^q.a * denom^q.b : ℕ) : ℝ) / ((y^q.a : ℕ) : ℝ) := by
    have h : 0 < (q.b : ℝ) := by exact_mod_cast q.pos
    rw [pow_one, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (x : ℝ)/y),
      Node.p, div_mul_cancel₀ _ h.ne', Real.rpow_natCast, div_pow]
    push_cast
    ring
  have r := checked_spec q.b m q.pos
  constructor
  · apply le_of_pow_le_pow_left₀ q.pos.ne' (by positivity)
    rw [e, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (y^q.a) r.1).trans (Nat.div_mul_le_self _ _)
  apply le_of_pow_le_pow_left₀ q.pos.ne' (by positivity)
  rw [e, div_le_iff₀ (by positivity), mul_comm _ (↑(y^q.a : ℕ) : ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ _ (show 0 < y^q.a by positivity)).le.trans
    (Nat.mul_le_mul_left (y^q.a) r.2)

end Shannon.Four.Cert
