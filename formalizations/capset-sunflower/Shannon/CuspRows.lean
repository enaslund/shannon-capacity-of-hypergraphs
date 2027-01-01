module

public import Shannon.CuspPrice
public import Shannon.AxialRows

@[expose] public section

/-!
# Charging the eleven-center construction

Only the first pair needs a separate comparison. All subsequent
pairs use the usual rule with the same eleven centers.
-/

namespace Shannon.Axial.Cusp
open Tensor Target Tangent Axes

structure Lines where
  p : ℕ
  q : ℕ
  ordinary : Power
  west : Power
  east : Power

variable (b : Book)

def branch (x y p q : Price) (i : ℕ) (j : ℕ × ℕ) :=
  support b j.2 (support b i (x * y * p) (y * q + x * y * N 10))
    (support b j.1 (x * q) (p + x * N 12) + y)

def initial (i : ℕ) (l : Lines) (r : Round) : State :=
  let v := ratio b i
  let u := N 64 + Axes.power b l.ordinary (N 32 * v) (N 4 * v)
  let p := support b l.p u (N 40 * v + Axes.power b l.west (N 32 + N 4 * v) (N 6))
  let q := support b l.q u (N 24 + N 48 * v + Axes.power b l.east (N 20) (N 2))
  let x := ratio b r.x
  let y := ratio b r.y
  let a := branch b x y p q r.left r.p
  let c := branch b y x q p r.right r.q
  ⟨N 11, a, a, a, c, c, c, Y b r.x * Y b r.y⟩

def row (i : ℕ) (l : Lines) (r : Round) (rs : List Round) :=
  finish b (initial b i l r) rs * (Y b i * b.inverse 3 ^ 6)

variable (M : Market)

private lemma branch_ok {x y p q : Price} {x' y' p' q' : ℝ}
    (hx : M.Valid b x x') (hy : M.Valid b y y') (hp : M.Valid b p p') (hq : M.Valid b q q')
    (i : ℕ) (j : ℕ × ℕ) :
    M.Valid b (branch b x y p q i j) (arm M.V x' y' p' q') := by
  have a := hx.mul hy
  have d := (a.mul hp).support ((hy.mul hq).add (a.mul (M.literal b 10))) i
  have c := (hx.mul hq).support (hp.add (hx.mul (M.literal b 12))) j.1
  exact d.support (c.add hy) j.2

theorem row_ok (i : ℕ) (l : Lines) (r : Round) (rs : List Round) :
    M.Valid b (row b i l r rs) 1 := by
  have num := M.literal b
  have v := M.vratio b i
  have u := (num 64).add (power_ok b M l.ordinary ((num 32).mul v) ((num 4).mul v))
  have p := u.support (((num 40).mul v).add
    (power_ok b M l.west ((num 32).add ((num 4).mul v)) (num 6))) l.p
  have q := u.support (((num 24).add ((num 48).mul v)).add
    (power_ok b M l.east (num 20) (num 2))) l.q
  have x := M.vratio b r.x
  have y := M.vratio b r.y
  have a := branch_ok b M x y p q r.left r.p
  have c := branch_ok b M y x q p r.right r.q
  have hp := div_pos (pow_pos (M.gamma b).pos 6) (M.t i).yp
  have h := start M.V (M.t i) (M.t r.x) (M.t r.y)
  apply pay b M i
  refine finish_ok b M rs (init := initial b i l r)
    (q := prices M.V (M.t r.x).v (M.t r.y).v (M.t i).v)
    (h₀ := capacity C3 ^ 6 / (M.t i).y / ((M.t r.x).y * (M.t r.y).y)) ?_
  refine ⟨.finite h, num 11, a, a, a, c, c, c, div_pos hp (mul_pos (M.t r.x).yp (M.t r.y).yp), ?_⟩
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne']
  exact (M.y b r.x).mul (M.y b r.y)

end Shannon.Axial.Cusp
