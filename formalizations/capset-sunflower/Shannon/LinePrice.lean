module

public import Shannon.AxialPrices
public import Shannon.TritLine

@[expose] public section

/-!
# Evaluating the supporting planes in the rank comparisons

Apply the quadratic estimate with r = 13/2000 at two different
exponents. In the second estimate the supporting line with frequency
0.94 uses both letters of the ordered pair. A convex combination
gives one lower bound valid at every positive exceptional weight.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

variable (b : Book)

def fraction :=
  Price.fixed 50022 100000000000 +
  Price.fixed 64100282 100000000000 * b.direct 1 +
  Price.fixed 96575285792 100000000000 * scored b +
  Price.fixed 300278 100000000000 * ratio b anchorSample

def slope := b.direct 3 * fraction b * Price.fixed 1000000 8154846

def flat :=
  b.direct 3 * fraction b * Price.fixed 100 768 * IX b flatSample *
    (Price.fixed 88 100 + b.direct 3 * Price.fixed 1 128 * IY b flatSample)

def steep :=
  Price.fixed 68 100 * Price.fixed 1006478875 1000000000 * slope b +
  Price.fixed 32 100 * Price.fixed 10064775265 10000000000 * flat b

def plane (a c d : Price) :=
  Price.fixed 999978875 1000000000 * (a + c) +
  steep b * d

variable (M : Market)

lemma fraction_ok :
    M.Valid b (fraction b)
      (Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t anchorSample).v) := by
  have h := (((M.rational b 50022 100000000000).add
    ((M.rational b 64100282 100000000000).mul
      (M.coeff b))).add
    ((M.rational b 96575285792 100000000000).mul
      (M.rankScore b))).add
    ((M.rational b 300278 100000000000).mul
      (M.vratio b anchorSample))
  unfold fraction Wave.retained
  convert h using 1
  norm_num

lemma flat_ok :
    M.Valid b (flat b)
      (Wave.flatSlope (M.t flatSample)
        (Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t anchorSample).v)) := by
  have a := (((M.gamma b).mul (fraction_ok b M)).mul
    (M.rational b 100 768)).mul (M.ix b flatSample)
  have c := (M.rational b 88 100).add
    (((M.gamma b).mul (M.rational b 1 128)).mul (M.iy b flatSample))
  unfold flat Wave.flatSlope
  convert a.mul c using 1
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma plane_ok {a c d : Price} {u v w : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    M.Valid b (plane b a c d) (K M.V u v w) := by
  have h := ((M.gamma b).mul (fraction_ok b M)).mul
    (M.rational b 1000000 8154846)
  have l := M.rational b 999978875 1000000000
  have p := (M.rational b 68 100).mul
    (M.rational b 1006478875 1000000000)
  have q := (M.rational b 32 100).mul
    (M.rational b 10064775265 10000000000)
  have z := (p.mul h).add (q.mul (flat_ok b M))
  apply ((l.mul (ha.add hc)).add (z.mul hd)).mono
  have s := Wave.tilted (13 / 2000) M.anchor (by linarith [M.lo]) M.hi M.point
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos
  have t := Wave.flat (13 / 2000) M.anchor M.flat (by linarith [M.lo]) M.hi M.point
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos
  have hpos := mul_pos (flat_ok b M).pos hd.pos
  unfold Wave.slope at s
  norm_num at s t ⊢
  linarith only [s, t, hpos]

end Shannon.Axial.Axes

/-!
## Evaluating binary and ternary lines

A natural number picks a supporting functional. The first few codes
stand for estimates that use no contact. Every code is valid at all
positive weights, so no maximization is needed when checking the proof.
-/

namespace Shannon.Axial
open Tensor Target Tangent

variable (b : Book)

/-- The two singleton prices, the slope at zero, and the binary contacts. -/
def line (i : ℕ) (a c : Price) : Price :=
  match i with
  | 0 => a
  | 1 => c
  | 2 => c + a * b.inverse 5
  | j + 3 => support b j a c

/-- For a ternary line the two equal weights come first. After the
five basic estimates use a ternary contact or group two letters. -/
def triple (i : ℕ) (a c : Price) : Price :=
  match i with
  | 0 => b.direct 3 * ((a + a + c) * Price.fixed 1 3)
  | 1 => a + a
  | 2 => a + c
  | 3 => Axes.plane b a a c
  | 4 => Axes.plane b a c a
  | j + 5 =>
    let k := j / 3
    if j % 3 = 0 then Grid.rest tritGrid k * IA b k * a + Grid.share tritGrid k * IB b k * c
    else if j % 3 = 1 then line b k (a + a) c else line b k (a + c) a

def half (a : Price) := a * Price.fixed 1 2

variable (M : Market) {a c : Price} {u v : ℝ}

lemma half_ok (h : M.Valid b a u) : M.Valid b (half a) (u / 2) := by
  simpa only [half, Nat.cast_one, Nat.cast_ofNat, mul_one_div] using
    h.mul (M.rational b 1 2)

lemma line_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (line b i a c) (S M.V u v) := by
  unfold line
  split
  · exact ha.mono (ordered.lower M.V ![u, v] 0)
  · exact hc.mono (ordered.lower M.V ![u, v] 1)
  · have h : M.Valid b (b.inverse 5) (Parity.width M.V)⁻¹ := M.inverse b 5
    apply (hc.add (ha.mul h)).mono
    rw [← div_eq_mul_inv]
    exact Parity.slope_lower M.V ha.pos.le hc.pos.le
  · exact ha.support hc _

lemma triple_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (triple b i a c) (K M.V u u v) := by
  have e := K_rotate M.V u u v
  have f := Trit.group M.V ha.pos hc.pos ha.pos
  rw [e] at f
  unfold triple
  split
  · have h := ((ha.add ha).add hc).mul (M.rational b 1 3)
    rw [Nat.cast_one, Nat.cast_ofNat, mul_one_div] at h
    exact ((M.gamma b).mul h).mono (Trit.plane M.V ha.pos ha.pos hc.pos)
  · exact (ha.add ha).mono (by rw [← two_mul]; exact K_lower M.V u v ha.pos.le)
  · exact (ha.add hc).mono ((show u + v ≤ S M.V (u + v) u from
      ordered.lower M.V ![u + v, u] 0).trans f)
  · exact Axes.plane_ok b M ha ha hc
  · rw [← e]
    exact Axes.plane_ok b M ha hc ha
  next j =>
    dsimp only
    split
    · have h := (M.tr (j / 3)).line ha.pos.le hc.pos.le
      simp only [div_eq_mul_inv] at h
      exact ((((M.trOther b _).mul (M.ia b _)).mul ha).add
        (((M.trWeight b _).mul (M.ib b _)).mul hc)).mono h
    split
    · exact (line_ok b M _ (ha.add ha) hc).mono (Trit.group M.V ha.pos ha.pos hc.pos)
    · exact (line_ok b M _ (ha.add hc) ha).mono f

end Shannon.Axial
