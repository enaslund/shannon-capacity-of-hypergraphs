module

public import Shannon.AxialPrices

@[expose] public section

/-!
# A common supporting plane for the rank comparisons

Apply the quadratic estimate with r = 13/2000 at two different
exponents. In the second estimate the supporting line with frequency
0.94 uses both letters of the ordered pair. A convex combination
gives one lower bound valid at every positive exceptional weight.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

variable (b : Book)

def fraction :=
  Price.fixed 12153686 100000000000 +
  Price.fixed 968095882 100000000000 * Price.direct (ref b) 1 +
  Price.fixed 86123096898 100000000000 * Price.direct (ref b) 4 +
  Price.fixed 16695977 100000000000 * ratio b 274

def slope := Price.direct (ref b) 3 * fraction b * Price.fixed 1000000 8154846

def flat :=
  Price.direct (ref b) 3 * fraction b * Price.fixed 100 768 * IX b 291 *
    (Price.fixed 88 100 + Price.direct (ref b) 3 * Price.fixed 1 128 * IY b 291)

def steep :=
  Price.fixed 68 100 * Price.fixed 1006478875 1000000000 * slope b +
  Price.fixed 32 100 * Price.fixed 10064775265 10000000000 * flat b

def plane (a c d : Price) :=
  Price.fixed 999978875 1000000000 * (a+c) +
  steep b * d

def terminal (a c : Price) := plane b a a c

variable (M : Market)

lemma fraction_ok :
    M.Valid b (fraction b) (Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t 274).v) := by
  have h := (((M.fixed b (by decide : 0 < 12153686) (by decide : 0 < 100000000000)).add
    ((M.fixed b (by decide : 0 < 968095882) (by decide : 0 < 100000000000)).mul
      (M.coeff b))).add
    ((M.fixed b (by decide : 0 < 86123096898) (by decide : 0 < 100000000000)).mul
      (M.rankScore b))).add
    ((M.fixed b (by decide : 0 < 16695977) (by decide : 0 < 100000000000)).mul
      (M.vratio b 274))
  unfold fraction Wave.retained
  convert h using 1
  norm_num

lemma flat_ok :
    M.Valid b (flat b)
      (Wave.flatSlope (M.t 291) (Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t 274).v)) := by
  have a := (((M.gamma b).mul (fraction_ok b M)).mul
    (M.fixed b (by decide : 0 < 100) (by decide : 0 < 768))).mul (M.ix b 291)
  have c := (M.fixed b (by decide : 0 < 88) (by decide : 0 < 100)).add
    (((M.gamma b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 128))).mul (M.iy b 291))
  unfold flat Wave.flatSlope
  convert a.mul c using 1
  norm_num only [Nat.cast_one,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma plane_ok {a c d : Price} {u v w : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    M.Valid b (plane b a c d) (K M.V u v w) := by
  have h := ((M.gamma b).mul (fraction_ok b M)).mul
    (M.fixed b (by decide : 0 < 1000000) (by decide : 0 < 8154846))
  have l := M.fixed b (by decide : 0 < 999978875) (by decide : 0 < 1000000000)
  have p := (M.fixed b (by decide : 0 < 68) (by decide : 0 < 100)).mul
    (M.fixed b (by decide : 0 < 1006478875) (by decide : 0 < 1000000000))
  have q := (M.fixed b (by decide : 0 < 32) (by decide : 0 < 100)).mul
    (M.fixed b (by decide : 0 < 10064775265) (by decide : 0 < 10000000000))
  have z := (p.mul h).add (q.mul (flat_ok b M))
  apply ((l.mul (ha.add hc)).add (z.mul hd)).mono
  have s := Wave.tilted (13/2000) M.anchor (by linarith [M.lo]) M.hi M.point
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos
  have t := Wave.flat (13/2000) M.anchor M.flat (by linarith [M.lo]) M.hi M.point
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos
  have hpos := mul_pos (flat_ok b M).pos hd.pos
  unfold Wave.slope at s
  norm_num at s t ⊢
  linarith only [s,t,hpos]

lemma terminal_ok {a c : Price} {u v : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (terminal b a c) (Base.terminal M.V u v) :=
  plane_ok b M ha ha hc

end Shannon.Axial.Axes
