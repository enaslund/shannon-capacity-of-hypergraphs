module

public import Shannon.FlowerSquare
public import Shannon.FlowerAxes
public import Shannon.AdmValTransfer

@[expose] public section

/-!
# The two ordered layouts of a six-position block

A tile uses one ratio tag or a crossed pair of ratio tags. An
additional contact may be used to price the outer signed gate. The
gate selectors are packed in twelve-bit fields. Each evaluation of
the low arm uses twelve selectors beginning at `start`.
-/

namespace Shannon.Flower.Wide
open Tensor Target

structure Tile where
  first : ℕ
  second : Option ℕ
  terminal : Option ℕ
  gates : ℕ

namespace Book
variable (b : Book)

def low (k : ℕ → ℕ) (start : ℕ) (v : Quote) :=
  let s := fun j => k (start+j)
  let u := b.ternaryLine (s 0) (s 1) v
  let x := b.sun (s 4) (v*b.sun (s 2) 1 3) (b.sun (s 3) 2 1)
  let y := b.sun (s 5) (v*b.point 6) (b.point 5)
  let z := b.sun (s 6) (5*(v*b.point 2)) (b.point 4)
  let a := b.sun (s 8) u (1 + b.sun (s 7) v 2)
  let d := b.sun (s 9) x (1+a)
  let e := b.sun (s 10) y (1+d)
  b.sun (s 11) z (1+e)

def last (terminal : Option ℕ) (k l : ℕ) (a c : Quote) :=
  match terminal with
  | none => b.tri k 1 a c
  | some i =>
    let x := b.atPoint i .bin 0
    let y := b.atPoint i .bin 1
    b.sun l (b.sun k (x*a) (x+y*c)) y

def sixCost (a : Quote) := a * (b.inv 3)^6

end Book

def Tile.price (b : Book) (t : Tile) :=
  let k := word 12 t.gates
  let v := b.tick t.first
  let x := b.sun (k 0) (v*b.point 0) (v+b.point 1)
  let y := b.low k 1 v
  let p := b.atPoint t.first .bin 1
  match t.second with
  | none => b.sixCost (b.last t.terminal (k 13) (k 14) x y * p)
  | some j =>
    let w := b.tick j
    let l := b.sun (k 13) (w*x) (w+y)
    let r := b.sun (k 27) (v*b.low k 14 w) (v+b.sun (k 26) (w*b.point 0) (b.point 1))
    b.sixCost (b.last t.terminal (k 28) (k 29) l r * p * b.atPoint j .bin 1)

namespace Panel
variable {b : Book} (M : Panel b)

lemma low (k : ℕ → ℕ) (o i : ℕ) :
    M.L (b.low k o (b.tick i)) (Wide.low M.V M.g.B M.g.W M.g.G (M.axis i)) := by
  let s := fun j => k (o+j)
  have v := M.tick i
  have u := M.ternaryLine (s 0) (s 1) v (M.axis_pos i)
  have x := M.sun (s 4) (v.mul (M.sun (s 2) M.one M.three)) (M.sun (s 3) M.two M.one)
  have y := M.sun (s 5) (v.mul M.oddBlock) M.pairs
  have z := M.sun (s 6) (M.five.mul (v.mul M.u)) M.fiveBlock
  have a := M.sun (s 8) u (M.plus M.one (M.sun (s 7) v M.two))
  have d := M.sun (s 9) x (M.plus M.one a)
  have e := M.sun (s 10) y (M.plus M.one d)
  exact M.sun (s 11) z (M.plus M.one e)

lemma last (terminal : Option ℕ) (k l : ℕ) {a c : Quote} {u v : ℝ}
    (ha : M.L a u) (hc : M.L c v) : M.L (b.last terminal k l a c) (A M.V 1 u v) := by
  cases terminal with
  | none => exact M.tri k M.one ha hc
  | some i =>
    have x := M.point i .bin 0
    have y := M.point i .bin 1
    have h := AdmVal.END M.V zero_le_one hc.nonneg ha.nonneg x.nonneg y.nonneg
    rw [M.unit_pair,mul_one,mul_one,mul_one,A_swap] at h
    exact (M.sun l (M.sun k (x.mul ha) (M.plus x (y.mul hc))) y).mono h

lemma sixCost {a : Quote} {r : ℝ} (h : M.L a r) (e : r ≤ S M.V 1 1 ^ 6) :
    M.L (b.sixCost a) 1 := by
  have p := (M.inverse 3).pow 6
  change M.L _ ((S M.V 1 1)⁻¹ ^ 6) at p
  rw [inv_pow] at p
  have hp : 0 < S M.V 1 1 := zero_lt_one.trans_le M.lowerS
  exact (h.mul p).mono ((mul_inv_le_iff₀ (pow_pos hp 6)).mpr (by rwa [one_mul]))

theorem tile (t : Tile) : M.L (Tile.price b t) 1 := by
  let k := word 12 t.gates
  let i := t.first
  have v := M.tick i
  have x := M.sun (k 0) (v.mul M.p) (M.plus v M.q)
  have y := M.low k 1 i
  unfold Tile.price
  split
  · have a := M.last t.terminal (k 13) (k 14) x y
    exact M.sixCost (M.charge i a (M.g.tile _ (M.axis_pos i))) le_rfl
  next j _ =>
    have w := M.tick j
    have l := M.sun (k 13) (w.mul x) (M.plus w y)
    have r := M.sun (k 27) (v.mul (M.low k 14 j)) (M.plus v (M.sun (k 26) (w.mul M.p) M.q))
    have e := M.g.crossed _ _ (M.axis_pos i) (M.axis_pos j)
    rw [mul_right_comm] at e
    have a := M.last t.terminal (k 28) (k 29) l r
    exact M.sixCost (M.charge j (M.charge i a e) le_rfl) le_rfl

end Panel
end Shannon.Flower.Wide
