module

public import Shannon.FlowerAxes

@[expose] public section

/-!
# The four-position layers and their tags

The three nonempty masks of a binary square are crossed with the
four-corner alphabet and two normalized binary positions. On each
of the two singleton masks one of these positions separates three
cells into two layers. We price the resulting 36 cells in seven steps.
-/

noncomputable section
namespace Shannon.Flower.Mask.Corner
open Tensor Target Region Trees
open Trees.Tree (leaf pair)

private def address (n : ℕ) :=
  (((Fin.ofNat 3 (n / 16), Fin.ofNat 4 (n / 4)), Fin.ofNat 2 (n / 2)), Fin.ofNat 2 n)

private def sum := pair false 0
private def ord := pair true 0
private def atom (i j f g : ℕ) := leaf (16 * i + 4 * j + 2 * f + g)
private def left (j f : ℕ) := ord (atom 1 j f 0) (atom 1 j f 1)
private def right (j g : ℕ) := ord (atom 2 j 0 g) (atom 2 j 1 g)

private def full (j : ℕ) :=
  ord (ord (atom 0 j 0 0) (atom 0 j 0 1)) (ord (atom 0 j 1 0) (atom 0 j 1 1))

private def staircase :=
  let r := ord (full 2) (full 1)
  let r := ord r (sum (left 3 0) (full 0))
  let r := ord r (sum (sum (left 0 0) (left 1 0)) (right 3 0))
  let r := ord r (sum (sum (left 3 1) (right 0 0)) (right 1 0))
  let r := ord r (sum (sum (left 0 1) (left 1 1)) (right 3 1))
  ord r (sum (right 0 1) (right 1 1))

local instance binary (i j k) : Decidable (S2 i j k) := by unfold S2; infer_instance

variable {T : Graph} (V : Global T) {t w a b c d x y u v : ℝ}

def stairs (t w a b c d x y u v : ℝ) :=
  let r := S V (t * w * c) (t * w * b)
  let r := S V r (t * d * x + t * w * a)
  let r := S V r (t * a * x + t * b * x + w * d * u)
  let r := S V r (t * d * y + w * a * u + w * b * u)
  let r := S V r (t * a * y + t * b * y + w * d * v)
  S V r (w * a * v + w * b * v)

private theorem check :
    staircase.check (fun i => [address i])
      (together (together (together shape.H Corners.evenRel) S2) S2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem beam_stairs (ht : 0 < t) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hk : Corners.K V a b c d = 1) (hf : S V x y = 1) (hg : S V u v = 1) :
    Pay V (tagged t w 1) beam (stairs V t w a b c d x y u v) := by
  have p : Nonneg ![t * w, t, w] := by intro i; fin_cases i <;> simp <;> positivity
  have q : Nonneg ![a, b, c, d] := by intro i; fin_cases i <;> simp <;> positivity
  have l : Nonneg ![x, y] := by intro i; fin_cases i <;> simp <;> positivity
  have r : Nonneg ![u, v] := by intro i; fin_cases i <;> simp <;> positivity
  have h := (((Trees.Budget.model V shape p).pair (Trees.Budget.model V Corners.evenModel q)).pair
    (Trees.Budget.model V ordered l)).pair (Trees.Budget.model V ordered r)
  have z := h.tree address (R := together (together (together shape.H Corners.evenRel) S2) S2)
    (fun _ _ _ e => e) check
  simp only [staircase, ord, sum, full, left, right, atom, Trees.Tree.run, exactPrices,
    ↓reduceIte] at z
  norm_num [cross, ground, address, Fin.ofNat] at z
  have f {m : ℝ} (hm : 0 ≤ m) : S V (m * x) (m * y) = m := by rw [S_mul V hm, hf, mul_one]
  have g {m : ℝ} (hm : 0 ≤ m) : S V (m * u) (m * v) = m := by rw [S_mul V hm, hg, mul_one]
  have k {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) : S V (m * x * r) (m * y * r) = m * r := by
    rw [mul_right_comm m x, mul_right_comm m y, f (mul_nonneg hm hr)]
  change _ ≤ _ * Corners.K V a b c d * S V x y * S V u v at z
  rw [hk, hf, hg, mul_one, mul_one, mul_one] at z
  simp (disch := positivity) only [g, k, f] at z
  refine (price V ht hw).lower ?_ z
  have o {i j : ℝ} (hi : 0 < i) : 0 < S V i j := hi.trans_le (ordered.lower V ![i, j] 0)
  unfold stairs
  repeat apply o
  positivity

end Shannon.Flower.Mask.Corner
end

/-!
## Prices of the four-position layers

Four cycle edges use the same three-mask restriction. It is priced
either directly with a corner tag or with the two additional ordered
positions of the staircase. The last eight selectors are the same
in both constructions.
-/

namespace Shannon.Flower.Wide
open Tensor Target

namespace Book
variable (b : Book)

def beam (k : ℕ → ℕ) (i j : ℕ) (a c d e : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let x := b.sun (k 0) (t * w * c + t * d) (t * c + w * a * b.fee i)
  b.sun (k 2) (w * e * b.fee i) (b.sun (k 1) x (t * a + w * c))

def stairs (k : ℕ → ℕ) (i j : ℕ) (a c d e x y u v : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let r := b.sun (k 0) (t * w * d) (t * w * c)
  let r := b.sun (k 1) r (t * e * x + t * w * a)
  let r := b.sun (k 2) r (t * a * x + t * c * x + w * e * u)
  let r := b.sun (k 3) r (t * e * y + w * a * u + w * c * u)
  let r := b.sun (k 4) r (t * a * y + t * c * y + w * e * v)
  b.sun (k 5) r (w * a * v + w * c * v)

def layer (k : ℕ → ℕ) (i j h : ℕ) (r : Quote) :=
  let t := b.tick i
  let w := b.tick j
  let u := b.atPoint h .bin 0
  let z := b.atPoint h .bin 1
  let d := b.sun (k 0) (t * w * (1 + u)) (w + 1 + t * u)
  let v := b.sun (k 1) d (t + u * b.fee j)
  let p := b.sun (k 3) (4 * r) (b.sun (k 2) v (u + z * r))
  let q := b.sun (k 5) (b.sun (k 4) p 1) (1 + z)
  b.sun (k 7) (b.sun (k 6) q (1 + z)) 1 * b.atPoint i .bin 1 * b.atPoint j .bin 1 * b.inv 5

end Book

inductive Layer
  | odd (gates : ℕ)
  | wide (i j h l gates : ℕ)
  | stairs (i j h l x y gates : ℕ)

def Layer.price (b : Book) : Layer → Quote
  | .odd g =>
    let k := word 12 g
    b.sun (k 2) (b.sun (k 0) 2 1) (b.sun (k 1) 1 3 + 1) * b.inv 6
  | .wide i j h l g =>
    let a := b.atPoint l .corner
    let k := word 12 g
    b.layer (fun n => k (n + 3)) i j h (b.beam k i j (a 0) (a 1) (a 2) (a 3))
  | .stairs i j h l x y g =>
    let a := b.atPoint l .corner
    let v := b.atPoint x .bin
    let w := b.atPoint y .bin
    let k := word 12 g
    b.layer (fun n => k (n + 6)) i j h
      (b.stairs k i j (a 0) (a 1) (a 2) (a 3) (v 0) (v 1) (w 0) (w 1))

open Mask in
private lemma odd_le {T : Graph} (V : Global T) :
    S V (S V 2 1) (S V 1 3 + 1) ≤ G V := by
  have a := row V (fun _ => show (0 : ℝ) < 1 from one_pos) (l := [58, 54]) (by decide)
  have c := row V (fun _ => show (0 : ℝ) < 1 from one_pos) (l := [6, 10, 18]) (by decide)
  have atSite (i : ℕ) := single V (w := Mask.unit) (x := i) one_pos
  have r := ((atSite 30).ord c (by decide)).sum (atSite 34) (by decide)
  have s := ((a.ord (atSite 46) (by decide)).ord r (by decide)).bound (by decide)
  norm_num [Mask.unit] at s
  exact s

namespace Panel
variable {b : Book} (M : Panel b)

private lemma unit_four (i : ℕ) :
    Corners.K M.V (M.x i .corner 0) (M.x i .corner 1) (M.x i .corner 2) (M.x i .corner 3) = 1 := by
  let x := M.x i .corner
  have e : (![x 0, x 1, x 2, x 3] : Fin 4 → ℝ) = x := by funext j; fin_cases j <;> rfl
  exact (congrArg (Corners.evenModel.price M.V) e).trans (M.law i .corner).unit

private lemma finish (i j h : ℕ) (k : ℕ → ℕ) {r : Quote} {a : ℝ} (hr : M.L r a)
    (e : Mask.Pay M.V (Mask.tagged (M.axis i) (M.axis j) 1) Mask.beam a) :
    M.L (b.layer k i j h r) 1 := by
  have t := M.tick i
  have w := M.tick j
  have u := M.point h .bin 0
  have z := M.point h .bin 1
  have d := M.sun (k 0) ((t.mul w).mul (M.one.add u)) ((w.add M.one).add (t.mul u))
  have v := M.sun (k 1) d (t.add (u.mul (M.fee j)))
  have p := M.sun (k 3) (M.four.mul hr) (M.sun (k 2) v (u.add (z.mul hr)))
  have q := M.sun (k 5) (M.sun (k 4) p M.one) (M.one.add z)
  have f := M.sun (k 7) (M.sun (k 6) q (M.one.add z)) M.one
  have l := Mask.Pairs.extended_le (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _)
    (M.unit_pair h) e
  rw [mul_right_comm] at l
  exact M.pay_block 5 (M.charge j (M.charge i f l) le_rfl) le_rfl

theorem layer (s : Layer) : M.L (Layer.price b s) 1 := by
  cases s with
  | odd g =>
    let k := word 12 g
    have a := M.sun (k 2) (M.sun (k 0) M.two M.one) ((M.sun (k 1) M.one M.three).add M.one)
    exact M.pay_block 6 a (odd_le M.V)
  | wide i j h l g =>
    let k := word 12 g
    have t := M.tick i
    have w := M.tick j
    have a := M.point l .corner 0
    have c := M.point l .corner 1
    have d := M.point l .corner 2
    have e := M.point l .corner 3
    have f := M.sun (k 0) (((t.mul w).mul c).add (t.mul d))
      ((t.mul c).add ((w.mul a).mul (M.fee i)))
    have r := M.sun (k 2) ((w.mul e).mul (M.fee i))
      (M.sun (k 1) f ((t.mul a).add (w.mul c)))
    exact M.finish i j h (fun n => k (n + 3)) r (Mask.Corner.beam_tagged M.V
      (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.unit_four l))
  | stairs i j h l m n g =>
    let k := word 12 g
    have t := M.tick i
    have w := M.tick j
    have a := M.point l .corner 0
    have c := M.point l .corner 1
    have d := M.point l .corner 2
    have e := M.point l .corner 3
    have x := M.point m .bin 0
    have y := M.point m .bin 1
    have u := M.point n .bin 0
    have v := M.point n .bin 1
    have r := M.sun (k 0) ((t.mul w).mul d) ((t.mul w).mul c)
    have r := M.sun (k 1) r (((t.mul e).mul x).add ((t.mul w).mul a))
    have r := M.sun (k 2) r ((((t.mul a).mul x).add ((t.mul c).mul x)).add ((w.mul e).mul u))
    have r := M.sun (k 3) r ((((t.mul e).mul y).add ((w.mul a).mul u)).add ((w.mul c).mul u))
    have r := M.sun (k 4) r ((((t.mul a).mul y).add ((t.mul c).mul y)).add ((w.mul e).mul v))
    have r := M.sun (k 5) r (((w.mul a).mul v).add ((w.mul c).mul v))
    exact M.finish i j h (fun i => k (i + 6)) r (Mask.Corner.beam_stairs M.V
      (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.unit_four l) (M.unit_pair m) (M.unit_pair n))

end Panel
end Shannon.Flower.Wide
