module

public import Shannon.ShortPrice

@[expose] public section

/-!
# Pricing projected flags and two insertion rows

Each point step uses one fixed supporting line. These contacts are
only witnesses, and no optimality of the selected indices is needed.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent Layer.Active

def normalIndex : ℕ → ℕ
  | 0 => 243
  | 1 => 221
  | 2 => 219
  | 3 => 216
  | _ => 215

def normalPoints (b : Book) : ℕ → Price
  | 0 => N 1
  | d + 1 => support b (normalIndex d) (N (2 ^ (d + 1))) (normalPoints b d)

private lemma points_ok (b : Book) (M : Market) (d : ℕ) :
    M.Valid b (normalPoints b d) (Projective.pt M.V d) := by
  induction d with
  | zero => exact M.one b
  | succ d ih =>
    have v := (M.num b (show 0 < 2 ^ (d + 1) by positivity)).support ih (normalIndex d)
    rw [Nat.cast_pow, Nat.cast_ofNat] at v
    exact v.mono (Projective.le_pt M.V d)

def normalCoeff (i : Fin 7) := Price.fixed (Normal.coeff i).1 (Normal.coeff i).2

def normalFactor (b : Book) :=
  normalCoeff 0 + normalPoints b 1 * normalCoeff 1 + normalPoints b 2 * normalCoeff 2 +
    normalPoints b 3 * normalCoeff 3 + normalPoints b 4 * normalCoeff 4 +
    normalPoints b 5 * normalCoeff 5 + normalPoints b 6 * normalCoeff 6

lemma normalFactor_ok (b : Book) (M : Market) :
    M.Valid b (normalFactor b) (2 * Normal.factor M.V) := by
  have c (i : Fin 7) : M.Valid b (normalCoeff i) (Normal.weight i) :=
    M.fixed b (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have p (i : Fin 7) := (points_ok b M i).mul (c i)
  have h := (c 0).add (p 1)
  rw [Normal.factor, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact ((((h.add (p 2)).add (p 3)).add (p 4)).add (p 5)).add (p 6)

end Shannon.Axial.Axes

/-!
## Prices for the two insertion rows

The four discounts propagate the recovered flags from the point
comparison through the four signed splits.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent Layer.Active

def discount (b : Book) (i j k : ℕ) :=
  Price.fixed i k + Price.fixed j k * b.direct 1

def extraGain (b : Book) :=
  Price.fixed 48987832540941 144678138029277184 * b.direct 3 *
    b.direct 4 * discount b 60 40 100 * discount b 9 1 10 *
    discount b 97 3 100 * discount b 31907 193 32100

/-- We need only a few lengths. Rounding up weakens the estimate since
the point prices decrease with the number of outside axes. -/
def lengths : List ℕ := [106, 109, 110, 117, 121, 122, 138, 143, 146, 147, 178, 185, 191, 205, 252]

def roundUp (n : ℕ) := max n ((lengths.find? (n ≤ ·)).getD n)

def adjust (b : Book) (i : ℕ) :=
  Price.fixed 65792880225 68452089856 + Price.fixed 2659209631 68452089856 * X b i

def doubleGain (b : Book) (i n : ℕ) :=
  adjust b i * (Price.fixed 2023711 2105344 * b.direct (meanKey (roundUp n)) + extraGain b) +
    X b i * Price.fixed 130305 33554432 * b.inverse 5 * normalFactor b

def mark (b : Book) :=
  b.direct secantKey * Price.fixed 166229995365 17592186044416 +
    b.direct 1 * Price.fixed 324311732955 17592186044416

variable (b : Book) (M : Market)

private lemma discount_ok {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    M.Valid b (discount b i j k) ((i : ℝ) / k + j / k * rate M.V) :=
  (M.fixed b hi hk).add ((M.fixed b hj hk).mul (M.coeff b))

lemma extraGain_ok :
    M.Valid b (extraGain b) (Wave.Two.bonus M.V (Wave.blend M.V M.q)) := by
  have p := ((M.rational b 48987832540941 144678138029277184).mul
    (M.gamma b)).mul (M.rankBlend b)
  have v := (p.mul (discount_ok b M (by decide : 0 < 60) (by decide : 0 < 40)
    (by decide : 0 < 100))).mul (discount_ok b M (by decide : 0 < 9) (by decide : 0 < 1)
      (by decide : 0 < 10))
  have w := (v.mul (discount_ok b M (by decide : 0 < 97) (by decide : 0 < 3)
    (by decide : 0 < 100))).mul (discount_ok b M (by decide : 0 < 31907) (by decide : 0 < 193)
      (by decide : 0 < 32100))
  unfold extraGain Wave.Two.bonus
  convert w using 1
  norm_num

lemma doubleGain_ok (i n : ℕ) :
    M.Valid b (doubleGain b i n) (Wave.Two.ordinaryGain M.V (M.t i).x M.q n) := by
  have h := Short.effective_bounds M.V n
  have e := Short.effective_anti M.V (show n ≤ roundUp n from le_max_left _ _)
  have f := Wave.blend_compare M.V h h (le_refl 0)
    (w := Short.effective M.V (roundUp n)) (by linarith)
  have l := M.toPanel.direct b (meanKey (roundUp n))
  rw [M.mean] at l
  have g := l.mono (show Wave.blend M.V (Short.effective M.V (roundUp n)) ≤
      Wave.blend M.V (Short.effective M.V n) by linarith only [f])
  have t : M.Valid b (b.inverse 5) (Parity.width M.V)⁻¹ := M.inverse b 5
  have p := (M.rational b 2023711 2105344).mul g
  have y := normalFactor_ok b M
  have a : M.Valid b (adjust b i) (Wave.Two.gainFactor (M.t i).x) := by
    simpa [adjust, Wave.Two.gainFactor] using (M.rational b 65792880225 68452089856).add
      ((M.rational b 2659209631 68452089856).mul (M.x b i))
  have v := (a.mul (p.add (extraGain_ok b M))).add
    ((((M.x b i).mul (M.rational b 130305 33554432)).mul t).mul y)
  unfold doubleGain Wave.Two.ordinaryGain Wave.Two.ordinaryPart
  convert v using 1

lemma mark_ok : M.Valid b (mark b) (Wave.Two.markPart M.V) := by
  have e := M.toPanel.direct b secantKey
  rw [M.secant_value] at e
  exact (e.mul (M.rational b 166229995365 17592186044416)).add
    ((M.coeff b).mul (M.rational b 324311732955 17592186044416))

end Shannon.Axial.Axes
