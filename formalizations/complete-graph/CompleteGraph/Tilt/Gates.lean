module

public import CompleteGraph.Tilt.Frame
public import Shannon.FlowerAxes

@[expose] public section

/-!
# Prices for scalar comparisons

The two changes to FlowerBasic are the weighted input and the
four-role shell. The binary normalizations from FlowerAxes and the
ternary inequality from FlowerSquare work at the same contacts.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

def first (b : Book) : Basic → Quote
  | .unit k => b.sun k (b.point 7) 1 * b.inv 3
  | .odd k =>
    let t := b.point 7
    b.house k (6*t) (t^6) (10*t^3) (10*t^3) * b.inv 0
  | a => a.price b

namespace Frame
variable {b : Book} (M : Frame b)

lemma sigma : M.L (b.point 3) (S M.V M.t 1) := M.direct 3
lemma u : M.L (b.point 2) (A M.V 1 1 1) := M.direct 2
lemma p : M.L (b.point 0) (shell M.V M.t) := M.direct 0
lemma q : M.L (b.point 1) (Mask.Q M.V) := M.direct 1
lemma fiveBlock : M.L (b.point 4) (Mask.B M.V) := M.direct 4
lemma pairs : M.L (b.point 5) (Mask.W M.V) := M.direct 5
lemma oddBlock : M.L (b.point 6) (Mask.G M.V) := M.direct 6

lemma pay_block (i : ℕ) {q : Quote} {r : ℝ} (hq : M.L q r) (h : r ≤ M.coord i) :
    M.L (q * b.inv i) 1 := by
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) (M.range i).1
  exact (hq.mul (M.inverse i)).mono ((mul_inv_le_iff₀ hp).mpr (by rwa [one_mul]))

theorem basic (a : Basic) : M.L (first b a) 1 := by
  cases a with
  | bound g i j upper =>
    cases upper
    · exact M.coeff_le i g _
    · exact M.point_le i g _
  | compare g i c => exact M.compare i g c
  | complete i => exact M.complete i
  | unit k => exact M.pay_block 3 (M.sun k M.mark M.one) le_rfl
  | signed k => exact M.pay_block 2 (M.tri k M.one M.one M.one) le_rfl
  | odd k => exact M.pay_block 0 (M.house k (M.six.mul M.mark)
      (M.mark.pow 6) (M.ten.mul (M.mark.pow 3)) (M.ten.mul (M.mark.pow 3))) le_rfl
  | even k => exact M.pay_block 1 (M.sun k (M.mul M.five M.u) M.fiveBlock) (Mask.p_even M.V)
  | five k => exact M.pay_block 4 (M.sun k M.oddBlock M.pairs) (Mask.p_five M.V)

end Frame

theorem Frame.triangle {b : Book} (M : Frame b) (k : ℕ)
    {a c d : Quote} {x y z : ℝ} (h : M.L a x) (e : M.L c y) (f : M.L d z) :
    M.L (b.triangle k a c d) (Target.K M.V x y z) := by
  refine Quote.Valid.twice (Quote.Valid.mono ?_
    (Square.bound M.V h.nonneg e.nonneg f.nonneg)) (h.mono (ternary.lower M.V ![x,y,z] 0))
  refine M.form .line k (u := ![2*x*y,x*x+y*y,2*z*(x+y)]) ?_
  intro i
  change Fin 3 at i
  fin_cases i
  · exact (M.two.mul h).mul e
  · exact (h.mul h).add (e.mul e)
  · exact (M.two.mul f).mul (h.add e)


noncomputable section
namespace Frame
variable {b : Book} (M : Frame b)

def axis (i : ℕ) := M.x i .bin 0 / M.x i .bin 1

lemma axis_pos (i : ℕ) : 0 < M.axis i := div_pos (M.xp _ _ _) (M.xp _ _ _)

lemma tick (i : ℕ) : M.L (b.tick i) (M.axis i) := by
  unfold Book.tick
  split
  next h =>
    rw [axis,div_eq_mul_inv,← M.coord_slot i .bin h,← M.coord_slot i .bin h]
    exact (M.direct _).mul (M.inverse _)
  · exact (M.axis_pos i).le

lemma unit_pair (i : ℕ) : S M.V (M.x i .bin 0) (M.x i .bin 1) = 1 := by
  have e : (![M.x i .bin 0,M.x i .bin 1] : Fin 2 → ℝ) = M.x i .bin :=
    by funext j; fin_cases j <;> rfl
  exact (congrArg (ordered.price M.V) e).trans (M.law i .bin).unit

lemma fee_eq (i : ℕ) : S M.V (M.axis i) 1 = (M.x i .bin 1)⁻¹ := by
  have h := M.unit_pair i
  rw [S_scale M.V _ _ (M.xp _ _ _).le (M.xp _ _ _)] at h
  exact eq_inv_of_mul_eq_one_right h

lemma fee (i : ℕ) : M.L (b.fee i) (S M.V (M.axis i) 1) := by
  rw [M.fee_eq]
  unfold Book.fee
  split
  next h => rw [← M.coord_slot i .bin h]; exact M.inverse _
  · exact (inv_pos.mpr (M.xp _ _ _)).le

lemma charge (i : ℕ) {a : Quote} {r u : ℝ} (ha : M.L a r)
    (h : r ≤ u*S M.V (M.axis i) 1) : M.L (a * b.atPoint i .bin 1) u := by
  rw [M.fee_eq] at h
  exact (ha.mul (M.point i .bin 1)).mono ((le_mul_inv_iff₀ (M.xp i .bin 1)).mp h)

end Frame
end

end Shannon.Complete.Tilt
