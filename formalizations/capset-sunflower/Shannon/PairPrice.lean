module

public import Shannon.ReturnPrice
public import Shannon.LinePrice
public import Shannon.CrossPower
public import Shannon.RootPrice

@[expose] public section

/-!
# Pricing words with two exceptional coordinates

The bracket has degree two, so its square root enters the weighted
mean with multiplicity two.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent Layer.Active.Chain.Cross

def factor (b : Book) := b.direct 3 * Price.fixed 1 3

def retain (b : Book) (i : ℕ) := Price.fixed 2032381 2097152 + Y b i * Price.fixed 64771 2097152

def pairs (b : Book) (i n : ℕ) (c : Price) :=
  slope b * fraction b * Y b i * Price.fixed 961 65536 *
    (N n * N (n + 1) * Price.fixed 1 2 * (c * c))

def pairBracket (b : Book) (i n j : ℕ) (h c : Price) :=
  let d := doubleGain b i n * (N (n + 1) * c)
  factor b * line b j
    ((d + mark b * h * X b i) * h)
    (retain b i * (h * h) + pairs b i n c)

variable (b : Book) (M : Market)

lemma factor_ok : M.Valid b (factor b) (capacity C3 / 3) := by
  have p := (M.gamma b).mul (M.rational b 1 3)
  rw [Nat.cast_one, Nat.cast_ofNat, mul_one_div] at p
  exact p

lemma retain_ok (i : ℕ) : M.Valid b (retain b i) (base (M.t i)) := by
  simpa [retain, base, div_eq_mul_inv] using (M.rational b 2032381 2097152).add
    ((M.y b i).mul (M.rational b 64771 2097152))

noncomputable def rateAt (M : Market) :=
  Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t anchorSample).v

lemma pairs_ok (i n : ℕ) (hn : 0 < n) {c : Price} {w : ℝ} (hc : M.Valid b c w) :
    M.Valid b (pairs b i n c)
      (Layer.Active.Chain.Cross.extra (M.t i) (rateAt M) (Wave.slope (rateAt M)) *
        (n * (n + 1 : ℝ) / 2 * w ^ 2)) := by
  have a := ((M.gamma b).mul (fraction_ok b M)).mul
    (M.rational b 1000000 8154846)
  have z : M.Valid b (slope b) (Wave.slope (rateAt M)) := by
    unfold slope Wave.slope rateAt
    convert a using 1
    norm_num
    ring
  have p := ((z.mul (fraction_ok b M)).mul (M.y b i)).mul
    (M.rational b 961 65536)
  have q := (((M.num b hn).mul (M.num b (Nat.succ_pos n))).mul
    (M.rational b 1 2)).mul (hc.mul hc)
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one_div, ← sq] at p q
  rw [Nat.cast_succ n] at q
  exact p.mul q

lemma pairBracket_ok (i n j : ℕ) (hn : 0 < n) {a c d : Price} {u v w : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    ∃ t, M.Valid b (pairBracket b i n j (a + c) d) t ∧
      (u + v) ^ (n - 1) * t ≤ K M.V u v w ^ (n + 1) := by
  have e := (doubleGain_ok b M i n).mul
    ((M.num b (Nat.succ_pos n)).mul hd)
  have h := ha.add hc
  have x := (e.add (((mark_ok b M).mul h).mul (M.x b i))).mul h
  have y := ((retain_ok b M i).mul (h.mul h)).add (pairs_ok b M i n hn hd)
  refine ⟨_, (factor_ok b M).mul (line_ok b M j x y), ?_⟩
  rw [← sq (u + v)]
  exact Wave.Two.extended M.anchor (M.t i) (by linarith [M.lo]) M.hi M.hΓ M.point n hn
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos

end Shannon.Axial.Axes

/-!
## Taking roots in the two-exception estimate

In a word of length k + 2, k coordinates supply the factor a + a.
The remaining two supply the quadratic bracket from `PairPrice`.
First bound its square root, then take the weighted mean with weights k and 2.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

/-- Use a word of length `k + 2`. The two insertions share the contact
at `contact`, and `line` selects a supporting line for their combined price.
The last two fields are rational estimates used when taking roots. -/
structure Power where
  k : ℕ
  contact : ℕ
  line : ℕ
  inner : ℕ
  root : ℕ

def power (b : Book) (p : Power) (a c : Price) : Price :=
  let h := a + a
  let q := pairBracket b p.contact (p.k + 1) p.line h c
  Price.mean p.k 2 p.root h (Price.mean 1 1 p.inner (N 1) q)

lemma power_ok (b : Book) (M : Market) (p : Power)
    {a c : Price} {u v : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (power b p a c) (K M.V u u v) := by
  obtain ⟨_, hq, h⟩ := pairBracket_ok b M p.contact (p.k + 1) p.line (Nat.succ_pos _) ha ha hc
  have hs := Price.Valid.mean (M.bounded b) (M.one b) hq (m := 1) (n := 1) p.inner
    (by decide) (Real.sqrt_pos.mpr hq.pos)
      (by rw [one_pow, one_mul, pow_one, Real.sq_sqrt hq.pos.le])
  refine Price.Valid.mean (M.bounded b) (ha.add ha) hs _ (by omega) (Trit.pos M.V ha.pos u v) ?_
  rw [Real.sq_sqrt hq.pos.le]
  exact h

end Shannon.Axial.Axes
