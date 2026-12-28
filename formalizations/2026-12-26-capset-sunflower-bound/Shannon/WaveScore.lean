module

public import Shannon.LinePrice
public import Shannon.WaveFive

@[expose] public section

/-!
# Two consecutive signed comparisons

The same five-position construction is used twice. The first result
determines the arm weight in the second comparison. All intermediate
estimates are increasing in the previously certified quantities.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent

/-- Three ordered contacts and the supporting lines in evaluation order. -/
structure Plan where
  i : ℕ
  j : ℕ
  k : ℕ
  lines : List ℕ

def Plan.pick (p : Plan) (n : ℕ) := p.lines[n]?.getD 0

variable (b : Book) (M : Market)

def five (p : Plan) (h : Price) :=
  let u := ratio b p.j
  let w := ratio b p.k
  let a := Axial.line b (p.pick 0) (u*h) (h+u)
  let c := h * IY b p.j
  let d := Axial.line b (p.pick 1) (w*h) (h+w)
  let e := h * IY b p.k
  let g := Price.direct (ref b) 3 * h
  let z := Axial.line b (p.pick 2) (N 2*h) (h+N 2)
  let t := triple b (p.pick 3) a c
  let l := Axial.line b (p.pick 5) (w*t) (Axial.line b (p.pick 4) (u*g) (z+u)+w)
  let r := triple b (p.pick 8) (Axial.line b (p.pick 6) (u*e) (d+u)) (Axial.line b (p.pick 7) (w*a) c)
  let s := Axial.line b (p.pick 10) (w*t) (Axial.line b (p.pick 9) (u*g) (g+u)+w)
  let left := Axial.line b (p.pick 11) (N 2*l) (r+N 2)
  let right := Axial.line b (p.pick 12) (N 2*r) (s+N 2)
  Y b p.i * Y b p.j * Y b p.k * Price.inverse (ref b) 3 ^ 2 *
    Axial.line b (p.pick 13) (ratio b p.i*left) (right+ratio b p.i)

set_option maxHeartbeats 650000 in
lemma five_ok (p : Plan) {h : Price} {v : ℝ} (hh : M.Valid b h v) :
    M.Valid b (five b p h) (A M.V 1 v v) := by
  have x := M.vratio b p.i
  have u := M.vratio b p.j
  have w := M.vratio b p.k
  have a := line_ok b M (p.pick 0) (u.mul hh) (hh.add u)
  have c := hh.mul (M.iy b p.j)
  have d := line_ok b M (p.pick 1) (w.mul hh) (hh.add w)
  have e := hh.mul (M.iy b p.k)
  rw [← div_eq_mul_inv] at c e
  have g := (M.gamma b).mul hh
  have two := M.two b
  have z := line_ok b M (p.pick 2) (two.mul hh) (hh.add two)
  have t := triple_ok b M (p.pick 3) a c
  have l := line_ok b M (p.pick 5) (w.mul t)
    ((line_ok b M (p.pick 4) (u.mul g) (z.add u)).add w)
  have r := triple_ok b M (p.pick 8) (line_ok b M (p.pick 6) (u.mul e) (d.add u))
    (line_ok b M (p.pick 7) (w.mul a) c)
  have s := line_ok b M (p.pick 10) (w.mul t)
    ((line_ok b M (p.pick 9) (u.mul g) (g.add u)).add w)
  have left := line_ok b M (p.pick 11) (two.mul l) (r.add two)
  have right := line_ok b M (p.pick 12) (two.mul r) (s.add two)
  have cost := (((M.y b p.i).mul (M.y b p.j)).mul (M.y b p.k)).mul ((M.gammaInv b).pow 2)
  rw [inv_pow,← div_eq_mul_inv] at cost
  exact (cost.mul (line_ok b M (p.pick 13) (x.mul left) (right.add x))).mono
    (orders5_le (M.t p.i) (M.t p.j) (M.t p.k) hh.pos)

def armPrice (p : Plan) (i j : ℕ) :=
  let h := N 2 + Price.direct (ref b) 0
  let g := five b p h
  let f := Grid.extend grid b i j (Price.fixed 1 16) (h * Price.fixed 1 8) (g * Price.fixed 1 8)
  Price.fixed 3 4 * (g * Price.fixed 1 8 + f * Price.fixed 1 8)

lemma arm_ok (p : Plan) (i j : ℕ) : M.Valid b (armPrice b p i j) (arm M.V M.q) := by
  have h := (M.two b).add (M.pointCost b)
  have g : M.Valid b _ (gateValue M.V M.q) := five_ok b M p h
  have a : M.Valid b (Price.fixed 3 4) (3/4) := by
    simpa using M.fixed b (by decide : 0 < 3) (by decide : 0 < 4)
  have c : M.Valid b (Price.fixed 1 16) (1/16) := by
    simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 16)
  have d : M.Valid b (Price.fixed 1 8) (1/8) := by
    simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 8)
  have e := c.extend (h.mul d) (g.mul d) i j
  rw [mul_one_div,mul_one_div,A_swap] at e
  have f := a.mul ((g.mul d).add (e.mul d))
  rw [mul_one_div,mul_one_div] at f
  exact f

def scoreRow (p : Plan) (i j : ℕ) (q : Plan) :=
  let a := armPrice b p i j
  let s := Price.fixed 15 512 * five b q (Price.fixed 512 15 * a) + Price.fixed 1 512
  (s + Price.fixed 9 841 * a) * Price.inverse (ref b) 4

lemma scoreRow_ok (p : Plan) (i j : ℕ) (q : Plan) : M.Valid b (scoreRow b p i j q) 1 := by
  have a := arm_ok b M p i j
  have c : M.Valid b (Price.fixed 512 15) (512/15) := by
    simpa using M.fixed b (by decide : 0 < 512) (by decide : 0 < 15)
  have d : M.Valid b (Price.fixed 15 512) (15/512) := by
    simpa using M.fixed b (by decide : 0 < 15) (by decide : 0 < 512)
  have e : M.Valid b (Price.fixed 1 512) (1/512) := by
    simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 512)
  have g : M.Valid b (Price.fixed 9 841) (9/841) := by
    simpa using M.fixed b (by decide : 0 < 9) (by decide : 0 < 841)
  have s := (d.mul (five_ok b M q (c.mul a))).add e
  rw [← second_eq] at s
  have z := s.add (g.mul a)
  exact (z.mul (M.inverse b 4)).mono (mul_inv_cancel₀ z.pos.ne').le

end Shannon.Axial.Wave
