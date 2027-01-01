module

public import Shannon.FlowerAxes
public import Shannon.FlowerGeomNest

@[expose] public section

/-!
# Seven-position restriction with nested signed inputs

The two signed gates of the high arm each use one additional
normalized binary tag. The lower shell averages the prices of the
two ten-element sums. The seven common ratio tags are settled after
the final signed gate.

`tags` contains nine eleven-bit indices, starting with the seven common
ones. `gates` contains the selectors for the three subtrees in
postorder, then the high, shell, low and final selectors. At a tagged
signed gate the inner selector uses the low eleven bits.
-/

namespace Shannon.Flower.Wide
open Tensor Target Cube

structure NestPlan where
  tags : ℕ
  gates : ℕ

namespace NestPlan
variable (f : NestPlan) (b : Book)

def tag (j : ℕ) := word 11 f.tags j
def gate (j : ℕ) := word 23 f.gates j

def part (x : ℕ) : ℕ → Quote
  | 0 => 1
  | n + 1 => if x.testBit n then part x n * b.tick (f.tag n) else part x n

def mass (x : ℕ) := f.part b x 7

def row (l : List ℕ) := l.foldl (fun z x => z + f.mass b x) .idle

def exit (e : Option ℕ) (k : ℕ) (a c d : Quote) :=
  match e with
  | none => b.tri k a c d
  | some i =>
    let x := b.atPoint i .bin 0
    let y := b.atPoint i .bin 1
    b.sun (k / 2048) (b.sun (k % 2048) (x * c) (x * a + y * d)) (y * a)

def visit (e : Option ℕ) : Mask.Tree → ℕ → Quote × ℕ
  | .row l, j => (f.row b l, j)
  | .add t u, j =>
    let a := visit e t j
    let c := visit e u a.2
    (a.1 + c.1, c.2)
  | .ord t u, j =>
    let a := visit e t j
    let c := visit e u a.2
    (b.sun (f.gate c.2) a.1 c.1, c.2 + 1)
  | .signed t u v, j =>
    let a := visit e t j
    let c := visit e u a.2
    let d := visit e v c.2
    (exit b e (f.gate d.2) a.1 c.1 d.1, d.2 + 1)

def settle (q : Quote) : ℕ → Quote
  | 0 => q
  | n + 1 => settle q n * b.atPoint (f.tag n) .bin 1

def price (b : Book) (f : NestPlan) :=
  let l := f.visit b (some (f.tag 7)) Nest.left 0
  let r := f.visit b (some (f.tag 8)) Nest.right l.2
  let o := f.visit b none Nest.other r.2
  let k := o.2
  let high := b.tri (f.gate k) (f.row b [1, 2, 4, 8, 16, 32, 64]) l.1 r.1
  let arm := (f.row b Nest.lowLeft + f.row b Nest.lowRight) * Quote.ratio 1 2
  let lo := b.house (f.gate (k + 1)) (f.row b Nest.lowCenter) (f.mass b 127) arm arm
  let low := b.sun (f.gate (k + 2)) lo o.1
  f.settle b (b.tri (f.gate (k + 3)) 1 high low) 7

noncomputable section
variable {b} (M : Panel b)

def v (i : ℕ) := M.axis (f.tag i)
def w := Mask.digits (f.v M) 0 7

private lemma range_eq (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext
  simp

private lemma mass_ok (x : ℕ) : M.L (f.mass b x) (f.w M x) := by
  unfold w Mask.digits mass
  rw [range_eq]
  generalize (7 : ℕ) = n
  induction n with
  | zero => rw [Finset.range_zero, Finset.prod_empty]; exact M.one
  | succ n ih =>
    rw [part, Finset.prod_range_succ]
    split
    · exact ih.mul (M.tick (f.tag n))
    · rw [mul_one]; exact ih

private lemma row_ok (l : List ℕ) : M.L (f.row b l) (l.map (f.w M)).sum := by
  suffices ∀ {q : Quote} {a : ℝ}, M.L q a →
      M.L (l.foldl (fun z x => z + f.mass b x) q) (a + (l.map (f.w M)).sum) by
    simpa only [row, zero_add] using this M.zero
  induction l with
  | nil =>
    intro q a h
    rw [List.map_nil, List.sum_nil, add_zero]
    exact h
  | cons x l ih =>
    intro q a h
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (M.plus h (f.mass_ok M x))

private lemma exit_ok (e : Option ℕ) (k : ℕ) {a c d : Quote} {u v w : ℝ}
    (ha : M.L a u) (hc : M.L c v) (hd : M.L d w) :
    M.L (exit b e k a c d) (A M.V u v w) := by
  cases e with
  | none => exact M.tri k ha hc hd
  | some i =>
    have x := M.point i .bin 0
    have y := M.point i .bin 1
    have h := Trees.signed_ordered M.V ha.nonneg hd.nonneg hc.nonneg x.nonneg y.nonneg
    rw [M.unit_pair, mul_one, A_swap] at h
    exact (M.sun (k / 2048) (M.sun (k % 2048) (x.mul hc) (M.plus (x.mul ha) (y.mul hd)))
      (y.mul ha)).mono h

lemma visit_ok (e : Option ℕ) (t : Mask.Tree) (j : ℕ) :
    M.L (f.visit b e t j).1 (t.eval M.V (f.w M)) := by
  induction t generalizing j with
  | row l => exact f.row_ok M l
  | add t u ht hu => exact M.plus (ht j) (hu _)
  | ord t u ht hu => exact M.sun _ (ht j) (hu _)
  | signed t u v ht hu hv => exact exit_ok M e _ (ht j) (hu _) (hv _)

lemma settle_ok {q : Quote} {a : ℝ} (h : M.L q a) (n : ℕ) :
    M.L (f.settle b q n) (a * (Mask.cost M.V (f.v M) 0 n)⁻¹) := by
  unfold Mask.cost
  rw [range_eq]
  induction n with
  | zero => rw [Finset.range_zero, Finset.prod_empty, inv_one, mul_one]; exact h
  | succ n ih =>
    rw [settle, Finset.prod_range_succ, mul_inv, ← mul_assoc, v, M.fee_eq, inv_inv]
    exact ih.mul (M.point _ _ _)

lemma price_ok : M.L (price b f) 1 := by
  have hl := f.visit_ok M (some (f.tag 7)) Nest.left 0
  let j := (f.visit b (some (f.tag 7)) Nest.left 0).2
  have hr := f.visit_ok M (some (f.tag 8)) Nest.right j
  let l := (f.visit b (some (f.tag 8)) Nest.right j).2
  have ho := f.visit_ok M none Nest.other l
  let k := (f.visit b none Nest.other l).2
  have x := f.row_ok M [1, 2, 4, 8, 16, 32, 64]
  have high := M.tri (f.gate k) x hl hr
  have half : M.L (.ratio 1 2) (1 / 2) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (Quote.Valid.ratio (x := M.delta) (m := 1) (by decide : 0 < 2))
  have a := (M.plus (f.row_ok M Nest.lowLeft) (f.row_ok M Nest.lowRight)).mul half
  rw [← mul_div_assoc, mul_one] at a
  have lo := M.house (f.gate (k + 1)) (f.row_ok M Nest.lowCenter) (f.mass_ok M 127) a a
  have low := M.sun (f.gate (k + 2)) lo ho
  have q := M.tri (f.gate (k + 3)) M.one high low
  have pos : 0 < Mask.cost M.V (f.v M) 0 7 := by
    apply Finset.prod_pos
    exact fun _ _ => zero_lt_one.trans_le (ordered.lower M.V ![_, 1] 1)
  apply (f.settle_ok M q 7).mono
  rw [mul_inv_le_iff₀ pos, one_mul]
  exact Nest.nest M.V (f.v M) (fun _ => M.axis_pos _)

end
end NestPlan

theorem Panel.nest {b : Book} (M : Panel b) (f : NestPlan) : M.L (NestPlan.price b f) 1 :=
  f.price_ok M

end Shannon.Flower.Wide
