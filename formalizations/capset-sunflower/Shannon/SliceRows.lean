module

public import Shannon.BasisRows
public import Shannon.SliceProjected
public import Shannon.ContactRows

@[expose] public section

/-!
# Prices of projected ternary sections

The two binary coordinates in a projected section may use different
contacts. Further ordered factors use the two-arm recursion.
-/

namespace Shannon.Axial.Slice
open Tensor Target Tangent

variable (b : Book)

def projected (i j l r : ℕ) (m c : Price) : Axes.State :=
  let v := ratio b i
  let w := ratio b j
  let h := N 8 + v * w
  let x := m * (N 64 + N 32 * (v + w) + N 48 * v * w) + N 8 * c * (v + w)
  let y := m * (N 32 + N 48 * (v + w) + N 24 * v * w) + c * h
  let p := support b l x y
  let q := support b r (x + c * h) y
  ⟨N 2 * m * h, p, q, q, p, q, q, N 1⟩

def sectionPrice (i j l r : ℕ) (rs : List Axes.Round) (m c : Price) :=
  Axes.finish b (projected b i j l r m c) rs * (Y b i * Y b j * b.inverse 3 ^ 5)

variable (M : Market)

private lemma projected_ok (i j l r : ℕ) {m c : Price} {a z : ℝ}
    (hm : M.Valid b m a) (hc : M.Valid b c z) :
    let v := (M.t i).v
    let w := (M.t j).v
    let k := Binary.s M.V v * Binary.s M.V w * (capacity C3 ^ 5 * K M.V a a z)
    Axes.Sound b M k (projected b i j l r m c) k
      (fun t => if t = 0 then 2 * a * Projected.base v w
        else S M.V (Projected.upper v w a z t) (Projected.lower v w a z)) := by
  have num := M.literal b
  have v := M.vratio b i
  have w := M.vratio b j
  have h := Projected.start M.V v.pos w.pos hm.pos hc.pos
  have hp := Trit.pos M.V hm.pos a z
  have hq := mul_pos (pow_pos (M.gamma b).pos 5) hp
  have hk := mul_pos (mul_pos (one_div_pos.mpr (M.t i).yp) (one_div_pos.mpr (M.t j).yp)) hq
  dsimp only
  rw [(M.t i).bill, (M.t j).bill] at h ⊢
  have e := (num 8).add (v.mul w)
  have t := hc.mul e
  have x := (hm.mul (((num 64).add ((num 32).mul (v.add w))).add (((num 48).mul v).mul w))).add
    (((num 8).mul hc).mul (v.add w))
  have y := (hm.mul (((num 32).add ((num 48).mul (v.add w))).add (((num 24).mul v).mul w))).add t
  have p := x.support y l
  have q := (x.add t).support y r
  refine ⟨.finite h, ((M.two b).mul hm).mul e, ?_, q, q, ?_, q, q, hk, M.unitRatio b hk⟩ <;>
    (change M.Valid b _ (S M.V (_ + (0 : ℝ)) _)
     rw [add_zero]
     exact p)

theorem section_ok (i j l r : ℕ) (rs : List Axes.Round) {m c : Price} {a z : ℝ}
    (hm : M.Valid b m a) (hc : M.Valid b c z) :
    M.Valid b (sectionPrice b i j l r rs m c) (K M.V a a z) := by
  have h := Axes.finish_ok b M rs (projected_ok b M i j l r hm hc)
  apply (h.mul (((M.y b i).mul (M.y b j)).mul ((M.gammaInv b).pow 5))).mono
  rw [(M.t i).bill, (M.t j).bill]
  have hg := (M.gamma b).pos
  have hy := (M.t i).yp
  have hz := (M.t j).yp
  exact le_of_eq (by field_simp)

end Shannon.Axial.Slice

/-!
## Projected sections on a line and a square

On a square, group the factors by the difference of their letters.
The two off-diagonal fibers have equal price and use the same section.
-/

namespace Shannon.Axial.Slice
open Tensor Target Tangent

structure Rule where
  i : ℕ
  j : ℕ
  l : ℕ
  r : ℕ
  rounds : List Axes.Round

variable (b : Book)

def applyRule (s : Rule) (m c : Price) := sectionPrice b s.i s.j s.l s.r s.rounds m c

def input (i : ℕ) := TB b i * IA b i

def single (i : ℕ) (r : Rule) :=
  applyRule b r (half (N 1 + N 1)) (input b i) * TA b i

def pair (i j : ℕ) (r : Rule) (l m : ℕ) :=
  let x := input b i
  let y := input b j
  triple b m (applyRule b r (half (x + y)) (N 1)) (triple b l (N 1) (x * y)) * (TA b i * TA b j)

variable (M : Market)

private lemma input_ok (i : ℕ) :
    M.Valid b (input b i) ((M.tr i).b * (M.tr i).a⁻¹) :=
  (M.trB b i).mul (M.ia b i)

theorem single_ok (i : ℕ) (r : Rule) : M.Valid b (single b i r) 1 := by
  have t := half_ok b M ((M.one b).add (M.one b))
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at t
  have h := section_ok b M r.i r.j r.l r.r r.rounds t (input_ok b M i)
  rw [Basis.unit M] at h
  apply (h.mul (M.trA b i)).mono
  exact (inv_mul_cancel₀ (M.tr i).ap.ne').le

theorem pair_ok (i j : ℕ) (r : Rule) (l m : ℕ) : M.Valid b (pair b i j r l m) 1 := by
  have x := input_ok b M i
  have y := input_ok b M j
  have p := Row.projection M zero_lt_one x.pos zero_lt_one y.pos
  dsimp only at p
  simp only [one_mul, mul_one] at p
  rw [add_comm ((M.tr j).b * _)] at p
  have w := section_ok b M r.i r.j r.l r.r r.rounds (half_ok b M (x.add y)) (M.one b)
  have h := (triple_ok b M m w (triple_ok b M l (M.one b) (x.mul y))).mono p
  rw [Basis.unit M, Basis.unit M] at h
  apply (h.mul ((M.trA b i).mul (M.trA b j))).mono
  have hi := (M.tr i).ap
  have hj := (M.tr j).ap
  exact le_of_eq (by field_simp)

end Shannon.Axial.Slice
