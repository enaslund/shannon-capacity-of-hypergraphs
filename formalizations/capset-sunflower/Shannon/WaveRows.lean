module

public import Shannon.PairPrice
public import Shannon.WaveSquare
public import Shannon.WaveQuad

@[expose] public section

/-!
# Order estimates, the ternary square and four-dimensional sections

The physical positions are ternary contacts of unit cost. Auxiliary
ordered positions are normalized by their two supporting weights.
-/

namespace Shannon.Axial
open Tensor Target Tangent

variable (b : Book) (M : Market)

def squareRow (i j k l p q r s : ℕ) :=
  let x := ratio b k
  let y := ratio b l
  let z := TA b i * TB b j + TB b i * TA b j
  let h := TA b i * TA b j
  let u := line b p (z + h * x * y * Y b l) (h * x + h * y * Y b l)
  let v := line b q u (h + h * x * Y b l)
  let w := line b r v (h * Y b l)
  line b s (N 2 * w * Y b k) (TB b i * TB b j)

lemma squareRow_ok (i j k l p q r s : ℕ) :
    M.Valid b (squareRow b i j k l p q r s) 1 := by
  have x := M.vratio b k
  have y := M.vratio b l
  have z := ((M.trA b i).mul (M.trB b j)).add ((M.trB b i).mul (M.trA b j))
  have h := (M.trA b i).mul (M.trA b j)
  have u := line_ok b M p (z.add (((h.mul x).mul y).mul (M.y b l)))
    ((h.mul x).add ((h.mul y).mul (M.y b l)))
  have v := line_ok b M q u (h.add ((h.mul x).mul (M.y b l)))
  have w := line_ok b M r v (h.mul (M.y b l))
  apply (line_ok b M s (((M.two b).mul w).mul (M.y b k)) ((M.trB b i).mul (M.trB b j))).mono
  exact (Wave.sunpair (M.t k) (M.t l) (M.tr i).ap (M.tr i).bp (M.tr j).ap (M.tr j).bp).trans_eq
    (by rw [(M.tr i).unit, (M.tr j).unit, mul_one])

/-- With a uniform fourth coordinate the three sections have the same
price. Cancelling that coordinate gives the three-coordinate comparison. -/
def fourth : Option ℕ → Price × Price
  | none => (b.inverse 3, b.inverse 3)
  | some l => (TA b l, TB b l)

private lemma fourth_ok (l : Option ℕ) :
    ∃ x y, M.Valid b (fourth b l).1 x ∧ M.Valid b (fourth b l).2 y ∧ K M.V x x y = 1 := by
  cases l with
  | some i => exact ⟨_, _, M.trA b i, M.trB b i, (M.tr i).unit⟩
  | none => exact ⟨_, _, M.gammaInv b, M.gammaInv b, Trit.uniform M.V⟩

/-- The two types of section can use different power lengths. -/
def quadRow (i j k : ℕ) (l : Option ℕ) (p r : Axes.Power) (q s t : ℕ) :=
  let w := TA b i * TA b j * TA b k
  let m := TB b i * TA b j * TA b k
  let n := TA b i * (TB b j * TA b k + TA b j * TB b k)
  let z := TB b i * TB b j * TB b k
  let h := (fourth b l).1
  let f := (fourth b l).2
  let u := line b q (N 2 * (w * h + m * h + n * f)) (Axes.power b p (w * (N 2 * h + f)) (z * f))
  let v := line b s (N 2 * (w * h) + (m + n) * (h + f))
    (Axes.power b r (Price.fixed 3 2 * w * (h + f)) (z * h))
  triple b t v u

lemma quadRow_ok (i j k : ℕ) (l : Option ℕ) (p r : Axes.Power) (q s t : ℕ) :
    M.Valid b (quadRow b i j k l p r q s t) 1 := by
  have w := ((M.trA b i).mul (M.trA b j)).mul (M.trA b k)
  have m := ((M.trB b i).mul (M.trA b j)).mul (M.trA b k)
  have n := (M.trA b i).mul (((M.trB b j).mul (M.trA b k)).add ((M.trA b j).mul (M.trB b k)))
  have z := ((M.trB b i).mul (M.trB b j)).mul (M.trB b k)
  obtain ⟨a₀, b₀, h, f, hunit⟩ := fourth_ok b M l
  have u := line_ok b M q
    ((M.two b).mul (((w.mul h).add (m.mul h)).add (n.mul f)))
    (Axes.power_ok b M p (w.mul (((M.two b).mul h).add f)) (z.mul f))
  have a := M.rational b 3 2
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at a
  have v := line_ok b M s (((M.two b).mul (w.mul h)).add ((m.add n).mul (h.add f)))
    (Axes.power_ok b M r ((a.mul w).mul (h.add f)) (z.mul h))
  apply (triple_ok b M t v u).mono
  exact (Wave.Quad.bound M.V (M.tr i).ap (M.tr i).bp (M.tr j).ap (M.tr j).bp
    (M.tr k).ap (M.tr k).bp h.pos f.pos).trans_eq (by
    rw [(M.tr i).unit, (M.tr j).unit, (M.tr k).unit, hunit, one_mul, one_mul, one_mul])

end Shannon.Axial
