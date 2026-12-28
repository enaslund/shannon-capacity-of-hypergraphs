module

public import Shannon.FlowerOffer

@[expose] public section

/-!
# Evaluating the six-site restrictions

Use the same support prices for all appearances of the two main arms and
of the five-site price. The alternatives in the second arm differ only
in one internal price, so the evaluator accepts that price as an input.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

namespace Book

variable (b : Book)

def ratio (i : ℕ) := b.point (b.tx i) * b.inv (b.ty i)
def rebate (i : ℕ) := b.point (b.ty i)
def cost (i : ℕ) := b.inv (b.ty i)
def five := 5 * b.point 2
def sixCost := b.inv 3 ^ (6:ℕ)

def wPrice (triple : Bool) (i j k : ℕ) (g : Gates) :=
  let t := b.ratio i
  let w := b.ratio j
  let a := b.sun (g 2) (b.sun (g 0) 2 1) (1 + b.sun (g 1) 1 3)
  let r := b.sun (g 4) (b.sun (g 3) (t*w) t) w
  let f := b.cost k
  let u := if triple then
    let v := b.ratio k
    let d := b.sun (g 5) (t*w*(f+v)) (w*f+f+t*v)
    let e := b.sun (g 6) d (t*f+v*b.cost j)
    b.sun (g 9) (4*r*f) (b.sun (g 8) (b.sun (g 7) e (f+r)) 1) * b.rebate k
  else
    let p := b.sun (g 6) (b.sun (g 5) (2*t*w) (t+w+1)) (t+b.cost j)
    b.sun (g 10) (b.sun (g 8) (b.sun (g 7) (4*r) p) 2) (b.sun (g 9) 2 1)
  b.sun (g (if triple then 10 else 11)) a (u*b.rebate i*b.rebate j)

def tail (i : ℕ) (g : Gates) := b.sun (g 2) (b.ratio i * b.point 4) b.five

def layout (double : Bool) (i j : ℕ) (g : Gates) (tail : Quote) : Offer :=
  let v := b.ratio i
  let w := b.ratio j
  let x := b.sun (g 0) (v*b.point 0) (b.point 1+v)
  let y := b.sun (g 3) (b.sun (g 1) (v*b.five) (b.point 4)) (1+tail)
  if double then
    let x' := b.sun (g 4) (w*x) (y+w)
    let t := b.sun (g 7) (b.sun (g 5) (w*b.five) (b.point 4))
      (1+b.sun (g 6) (w*b.point 4) b.five)
    let y' := b.sun (g 9) (v*t) (b.sun (g 8) (w*b.point 0) (b.point 1)+v)
    ⟨1,x',y',b.sixCost*b.rebate i*b.rebate j⟩
  else ⟨1,x,y,b.sixCost*b.rebate i⟩

def single (i : ℕ) (g : Gates) := b.layout false i 0 g (b.tail i g)

end Book

namespace Panel

variable {b : Book} (M : Panel b)

lemma one : M.L 1 1 := Quote.Valid.one
lemma zero : M.L .idle 0 := le_rfl
lemma two : M.L 2 2 := by
  change M.L (.ratio 2 1) 2
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 2)
lemma three : M.L 3 3 := by
  change M.L (.ratio 3 1) 3
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 3)
lemma four : M.L 4 4 := by
  change M.L (.ratio 4 1) 4
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 4)
lemma five : M.L 5 5 := by
  change M.L (.ratio 5 1) 5
  simpa only [Nat.cast_ofNat] using (Quote.Valid.num (x := M.delta) 5)

lemma p : M.L (b.point 0) M.g.P := M.direct 0
lemma q : M.L (b.point 1) M.g.Q := M.direct 1
lemma unit : M.L (b.point 2) (A M.V 1 1 1) := M.direct 2
lemma sigma : M.L (b.point 3) (S M.V 1 1) := M.direct 3
lemma fivePos : M.L (b.point 4) M.g.B := M.direct 4
lemma pInv : M.L (b.inv 0) M.g.P⁻¹ := M.inverse 0
lemma qInv : M.L (b.inv 1) M.g.Q⁻¹ := M.inverse 1
lemma unitInv : M.L (b.inv 2) (A M.V 1 1 1)⁻¹ := M.inverse 2
lemma sigmaInv : M.L (b.inv 3) (S M.V 1 1)⁻¹ := M.inverse 3
lemma bInv : M.L (b.inv 4) M.g.B⁻¹ := M.inverse 4

lemma ratio (i : ℕ) : M.L (b.ratio i) (M.t i).v := by
  rw [Axial.Contact.v,div_eq_mul_inv]
  exact (M.x i).mul (M.iy i)

lemma cost (i : ℕ) : M.L (b.cost i) (S M.V (M.t i).v 1) := by
  rw [(M.t i).value,one_div]
  exact M.iy i

lemma rebate (i : ℕ) : M.L (b.rebate i) (S M.V (M.t i).v 1)⁻¹ := by
  rw [(M.t i).value,one_div,inv_inv]
  exact M.y i

lemma sixCost : M.L b.sixCost (S M.V 1 1 ^ 6)⁻¹ := by
  rw [← inv_pow]
  exact M.sigmaInv.pow _

lemma fiveUnit : M.L b.five (5*A M.V 1 1 1) := M.five.mul M.unit

lemma wPrice (triple : Bool) (i j k : ℕ) (g : Gates) :
    M.L (b.wPrice triple i j k g) M.g.B := by
  have t := M.ratio i
  have w := M.ratio j
  have a := M.sun (g 2) (M.sun (g 0) M.two M.one) (M.plus M.one (M.sun (g 1) M.one M.three))
  have r := M.sun (g 4) (M.sun (g 3) (t.mul w) t) w
  cases triple
  · have p := M.sun (g 6) (M.sun (g 5) ((M.two.mul t).mul w) (M.plus (M.plus t w) M.one))
      (M.plus t (M.cost j))
    have u := M.sun (g 10) (M.sun (g 8) (M.sun (g 7) (M.four.mul r) p) M.two)
      (M.sun (g 9) M.two M.one)
    have h := M.g.w2 _ _ (M.t i).vp (M.t j).vp
    rw [div_eq_mul_inv,mul_inv,← mul_assoc] at h
    exact (M.sun (g 11) a ((u.mul (M.rebate i)).mul (M.rebate j))).mono h
  · have v := M.ratio k
    have f := M.cost k
    have d := M.sun (g 5) ((t.mul w).mul (M.plus f v))
      (M.plus (M.plus (w.mul f) f) (t.mul v))
    have e := M.sun (g 6) d (M.plus (t.mul f) (v.mul (M.cost j)))
    have u := M.sun (g 9) ((M.four.mul r).mul f)
      (M.sun (g 8) (M.sun (g 7) e (M.plus f r)) M.one)
    have h := M.g.w3 _ _ _ (M.t i).vp (M.t j).vp (M.t k).vp
    rw [div_eq_mul_inv,mul_inv,mul_inv,mul_comm (_ * _) _⁻¹,← mul_assoc,← mul_assoc] at h
    exact (M.sun (g 10) a (((u.mul (M.rebate k)).mul (M.rebate i)).mul (M.rebate j))).mono h

lemma layout {r : Quote} {z : ℝ} (i : ℕ) (g : Gates) (h : M.L r z)
    (u : A M.V 1 (X M.V M.g.P M.g.Q (M.t i).v)
       (S M.V (S M.V ((M.t i).v*(5*A M.V 1 1 1)) M.g.B) (1+z)) ≤
         S M.V 1 1 ^ 6 * S M.V (M.t i).v 1) :
    M.Active (b.layout false i 0 g r) := by
  have v := M.ratio i
  have x := M.sun (g 0) (v.mul M.p) (M.plus M.q v)
  have y := M.sun (g 3) (M.sun (g 1) (v.mul M.fiveUnit) M.fivePos) (M.plus M.one h)
  have d := M.sixCost.mul (M.rebate i)
  refine ⟨_,_,_,_,⟨M.one,x,y,d⟩,.inl zero_lt_one,?_⟩
  have p := mul_pos (pow_pos (Axial.sp M.V (a := 1) zero_lt_one) 6)
    (Axial.sp M.V (a := (M.t i).v) zero_lt_one)
  rw [← mul_inv,mul_inv_le_iff₀ p,one_mul]
  exact u

lemma single (i : ℕ) (g : Gates) : M.Active (b.single i g) :=
  M.layout i g (M.sun (g 2) ((M.ratio i).mul M.fivePos) M.fiveUnit)
    (M.g.shuffle _ (M.t i).vp)

lemma crane (i : ℕ) (g : Gates) {r : Quote}
    (h : M.L r (shellCost M.V 5 (M.t i).v (5*(1+(M.t i).v)))) :
    M.Covers (b.layout false i 0 g r) 1 :=
  (M.layout i g h (M.g.crane _ (M.t i).vp)).covers

lemma crane2 (i j : ℕ) (g : Gates) {r : Quote}
    (h : M.L r (shellCost M.V 5 (M.t i).v (5*(1+(M.t i).v)))) :
    M.Covers (b.layout true i j g r) 1 := by
  have v := M.ratio i
  have w := M.ratio j
  have x := M.sun (g 0) (v.mul M.p) (M.plus M.q v)
  have y := M.sun (g 3) (M.sun (g 1) (v.mul M.fiveUnit) M.fivePos) (M.plus M.one h)
  have left := M.sun (g 4) (w.mul x) (M.plus y w)
  have t := M.sun (g 7) (M.sun (g 5) (w.mul M.fiveUnit) M.fivePos)
    (M.plus M.one (M.sun (g 6) (w.mul M.fivePos) M.fiveUnit))
  have right := M.sun (g 9) (v.mul t) (M.plus (M.sun (g 8) (w.mul M.p) M.q) v)
  have d := (M.sixCost.mul (M.rebate i)).mul (M.rebate j)
  refine ⟨_,_,_,_,⟨M.one,left,right,d⟩,?_⟩
  have p := mul_pos (mul_pos (pow_pos (Axial.sp M.V (a := 1) zero_lt_one) 6)
    (Axial.sp M.V (a := (M.t i).v) zero_lt_one))
    (Axial.sp M.V (a := (M.t j).v) zero_lt_one)
  rw [← mul_inv,← mul_inv,mul_inv_le_iff₀ p,one_mul]
  exact M.g.crane2 _ _ (M.t i).vp (M.t j).vp

end Panel
end Shannon.Flower.Wide
