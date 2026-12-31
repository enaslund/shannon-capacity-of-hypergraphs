module

public import Shannon.ShortPrice
public import Shannon.NormalBid

@[expose] public section

/-!
# Prices for the two insertion rows

The four discounts propagate the recovered flags from the point
comparison through the four signed splits.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

def discount (b : Book) (i j k : ℕ) :=
  Price.fixed i k + Price.fixed j k * Price.direct (ref b) 1

def extraGain (b : Book) :=
  Price.fixed 12921292339621029 38280596832649216000 * Price.direct (ref b) 3 *
    Price.direct (ref b) 4 * discount b 55 45 100 * discount b 85 15 100 *
    discount b 955 45 1000 * discount b 62833 567 63400

def doubleGain (b : Book) :=
  Price.fixed 2874699108440523 2990671627550720 * Price.direct (ref b) 4 +
    extraGain b + Price.fixed 64897 16711680 * Price.inverse (ref b) 5 *
    normalFactor b

def mark (b : Book) := Price.direct (ref b) 1 * Price.fixed 239390235 8589934592

variable (b : Book) (M : Market)

private lemma discount_ok {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    M.Valid b (discount b i j k) ((i:ℝ)/k + j/k * rate M.V) :=
  (M.fixed b hi hk).add ((M.fixed b hj hk).mul (M.coeff b))

lemma extraGain_ok :
    M.Valid b (extraGain b) (Wave.Two.bonus M.V (Wave.blend M.V M.q)) := by
  have p := ((M.fixed b (by decide : 0 < 12921292339621029)
    (by decide : 0 < 38280596832649216000)).mul (M.gamma b)).mul (M.rankBlend b)
  have v := (p.mul (discount_ok b M (by decide : 0 < 55) (by decide : 0 < 45)
    (by decide : 0 < 100))).mul (discount_ok b M (by decide : 0 < 85) (by decide : 0 < 15)
      (by decide : 0 < 100))
  have w := (v.mul (discount_ok b M (by decide : 0 < 955) (by decide : 0 < 45)
    (by decide : 0 < 1000))).mul (discount_ok b M (by decide : 0 < 62833) (by decide : 0 < 567)
      (by decide : 0 < 63400))
  unfold extraGain Wave.Two.bonus
  convert w using 1
  norm_num

lemma doubleGain_ok :
    M.Valid b (doubleGain b) (Wave.Two.ordinaryPart M.V (Wave.blend M.V M.q)) := by
  have t : M.Valid b (Price.inverse (ref b) 5) (Parity.width M.V)⁻¹ := M.inverse b 5
  have p := (M.fixed b (by decide : 0 < 2874699108440523)
    (by decide : 0 < 2990671627550720)).mul (M.rankBlend b)
  have y := normalFactor_ok b M
  have v := (p.add (extraGain_ok b M)).add (((M.fixed b (by decide : 0 < 64897)
    (by decide : 0 < 16711680)).mul t).mul y)
  unfold doubleGain Wave.Two.ordinaryPart
  convert v using 1

lemma mark_ok : M.Valid b (mark b) (Wave.Two.markPart M.V) := by
  unfold mark Wave.Two.markPart
  convert (M.coeff b).mul (M.fixed b (by decide : 0 < 239390235) (by decide : 0 < 8589934592)) using 1

end Shannon.Axial.Axes
