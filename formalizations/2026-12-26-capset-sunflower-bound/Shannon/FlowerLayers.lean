module

public import Shannon.FlowerAxes

@[expose] public section

/-!
# Pricing the tagged four-position layers

Each row specifies contact indices followed by a list of twelve-bit
gate selectors. The two even-layer comparisons use two ratio tags
and a third normalized contact.
-/

namespace Shannon.Flower.Wide
open Tensor Target

namespace Book
variable (b : Book)

def layerOdd (k : ℕ → ℕ) (a c d : Quote) :=
  let x := b.sun (k 0) 2 1
  let y := 1 + b.sun (k 1) 1 3
  let l := b.sun (k 2) (d*x) (c*y+a*x)
  let r := b.sun (k 5) (b.sun (k 3) (2*c) d) (d + b.sun (k 4) c (3*d))
  b.tri (k 6) (a*y) l r

def bridge (k l : ℕ) (i j : ℕ) (u : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let d := b.sun k (t*w*(1+u)) (w+1+t*u)
  b.sun l d (t+u*b.fee j)

def narrow (k : ℕ → ℕ) (i j : ℕ) (u z : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let r := b.sun (k 1) (b.sun (k 0) (t*w) t) w
  let e := b.bridge (k 2) (k 3) i j u
  b.sun (k 6) (4*r) (b.sun (k 5) (b.sun (k 4) e (1+z*r)) z)

def wide (k : ℕ → ℕ) (i j : ℕ) (u z a c d e : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let x := b.sun (k 0) (t*w*c+t*d) (t*c+w*a*b.fee i)
  let r := b.sun (k 2) (w*e*b.fee i) (b.sun (k 1) x (t*a+w*c))
  let h := b.bridge (k 3) (k 4) i j u
  let p := b.sun (k 6) (4*r) (b.sun (k 5) h (u+z*r))
  b.sun (k 10) (b.sun (k 9) (b.sun (k 8) (b.sun (k 7) p 1) (1+z)) (1+z)) 1

def collectW (i j : ℕ) (a : Quote) :=
  a*b.atPoint i .bin 1*b.atPoint j .bin 1*b.inv 5

end Book

inductive Layer
  | odd (i gates : ℕ)
  | narrow (i j h gates : ℕ)
  | wide (i j h l gates : ℕ)

def Layer.price (b : Book) : Layer → Quote
  | .odd i g =>
    let a := b.atPoint i .tri
    b.layerOdd (word 12 g) (a 0) (a 1) (a 2) * b.inv 6
  | .narrow i j h g =>
    let t := b.atPoint h .bin
    b.collectW i j (b.narrow (word 12 g) i j (t 0) (t 1))
  | .wide i j h l g =>
    let t := b.atPoint h .bin
    let a := b.atPoint l .corner
    b.collectW i j (b.wide (word 12 g) i j (t 0) (t 1) (a 0) (a 1) (a 2) (a 3))

namespace Panel
variable {b : Book} (M : Panel b)

private lemma unit_three (i : ℕ) :
    A M.V (M.x i .tri 0) (M.x i .tri 1) (M.x i .tri 2) = 1 := by
  let x := M.x i .tri
  have e : (![x 0,x 1,x 2] : Fin 3 → ℝ) = x := by funext j; fin_cases j <;> rfl
  exact (congrArg (signed.price M.V) e).trans (M.law i .tri).unit

private lemma unit_four (i : ℕ) :
    Adm.K M.V (M.x i .corner 0) (M.x i .corner 1) (M.x i .corner 2) (M.x i .corner 3) = 1 := by
  let x := M.x i .corner
  have e : (![x 0,x 1,x 2,x 3] : Fin 4 → ℝ) = x := by funext j; fin_cases j <;> rfl
  exact (congrArg (Adm.evenModel.price M.V) e).trans (M.law i .corner).unit

lemma layerOdd (i : ℕ) (k : ℕ → ℕ) :
    M.L (b.layerOdd k (b.atPoint i .tri 0) (b.atPoint i .tri 1) (b.atPoint i .tri 2))
      M.g.G := by
  have a := M.point i .tri 0
  have c := M.point i .tri 1
  have d := M.point i .tri 2
  have x := M.sun (k 0) M.two M.one
  have y := M.plus M.one (M.sun (k 1) M.one M.three)
  have l := M.sun (k 2) (d.mul x) (M.plus (c.mul y) (a.mul x))
  have r := M.sun (k 5) (M.sun (k 3) (M.two.mul c) d)
    (M.plus d (M.sun (k 4) c (M.three.mul d)))
  exact (M.tri (k 6) (a.mul y) l r).mono
    (M.g.odd _ _ _ (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.unit_three i))

lemma bridge (k l i j : ℕ) {u : Quote} {a : ℝ} (h : M.L u a) :
    M.L (b.bridge k l i j u) (Wide.bridge M.V (M.axis i) (M.axis j) a) := by
  have t := M.tick i
  have w := M.tick j
  have d := M.sun k ((t.mul w).mul (M.plus M.one h)) (M.plus (M.plus w M.one) (t.mul h))
  exact M.sun l d (M.plus t (h.mul (M.fee j)))

private lemma collectW (i j : ℕ) {u : Quote} {a : ℝ} (h : M.L u a)
    (e : a ≤ M.g.W * S M.V (M.axis i) 1 * S M.V (M.axis j) 1) :
    M.L (b.collectW i j u) 1 := by
  rw [mul_right_comm] at e
  exact M.pay_block 5 (M.charge j (M.charge i h e) le_rfl) le_rfl

lemma narrow (i j h : ℕ) (k : ℕ → ℕ) :
    M.L (b.collectW i j (b.narrow k i j (b.atPoint h .bin 0) (b.atPoint h .bin 1))) 1 := by
  have t := M.tick i
  have w := M.tick j
  have u := M.point h .bin 0
  have z := M.point h .bin 1
  have r := M.sun (k 1) (M.sun (k 0) (t.mul w) t) w
  have d := M.bridge (k 2) (k 3) i j u
  exact M.collectW i j (M.sun (k 6) (M.four.mul r)
    (M.sun (k 5) (M.sun (k 4) d (M.plus M.one (z.mul r))) z))
    (M.g.narrow _ _ _ _ (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _) (M.unit_pair h))

lemma wide (i j h l : ℕ) (k : ℕ → ℕ) :
    M.L (b.collectW i j (b.wide k i j (b.atPoint h .bin 0) (b.atPoint h .bin 1)
      (b.atPoint l .corner 0) (b.atPoint l .corner 1) (b.atPoint l .corner 2)
      (b.atPoint l .corner 3))) 1 := by
  have t := M.tick i
  have w := M.tick j
  have u := M.point h .bin 0
  have z := M.point h .bin 1
  have a := M.point l .corner 0
  have c := M.point l .corner 1
  have d := M.point l .corner 2
  have e := M.point l .corner 3
  have x := M.sun (k 0) (M.plus ((t.mul w).mul c) (t.mul d))
    (M.plus (t.mul c) ((w.mul a).mul (M.fee i)))
  have r := M.sun (k 2) ((w.mul e).mul (M.fee i))
    (M.sun (k 1) x (M.plus (t.mul a) (w.mul c)))
  have v := M.bridge (k 3) (k 4) i j u
  have p := M.sun (k 6) (M.four.mul r) (M.sun (k 5) v (M.plus u (z.mul r)))
  have q := M.sun (k 8) (M.sun (k 7) p M.one) (M.plus M.one z)
  exact M.collectW i j (M.sun (k 10) (M.sun (k 9) q (M.plus M.one z)) M.one)
    (M.g.wide _ _ _ _ _ _ _ _ (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _)
      (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.unit_pair h) (M.unit_four l))

theorem layer (a : Layer) : M.L (Layer.price b a) 1 := by
  cases a with
  | odd i g => exact M.pay_block 6 (M.layerOdd i (word 12 g)) le_rfl
  | narrow i j h g => exact M.narrow i j h _
  | wide i j h l g => exact M.wide i j h l _

end Panel
end Shannon.Flower.Wide
