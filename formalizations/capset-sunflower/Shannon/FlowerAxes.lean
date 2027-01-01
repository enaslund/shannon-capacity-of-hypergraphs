module

public import Shannon.FlowerGates

@[expose] public section

/-!
# Binary tags in two normalizations

The unscaled contact has coordinates `(x,y)` and price one. In the
main computation we use `(x/y,1)` and charge an extra factor `y`
when settling the product.
-/

namespace Shannon.Flower.Wide
open Tensor Target

namespace Book
variable (b : Book)

def tick (i : ℕ) :=
  if b.kind i = .bin then b.point (b.slot i .bin 0) * b.inv (b.slot i .bin 1) else .idle

def fee (i : ℕ) :=
  if b.kind i = .bin then b.inv (b.slot i .bin 1) else .idle

end Book

noncomputable section
namespace Panel
variable {b : Book} (M : Panel b)

def axis (i : ℕ) := M.x i .bin 0 / M.x i .bin 1

lemma axis_pos (i : ℕ) : 0 < M.axis i := div_pos (M.xp _ _ _) (M.xp _ _ _)

lemma tick (i : ℕ) : M.L (b.tick i) (M.axis i) := by
  unfold Book.tick
  split
  next h =>
    rw [axis, div_eq_mul_inv, ← M.coord_slot i .bin h, ← M.coord_slot i .bin h]
    exact (M.direct _).mul (M.inverse _)
  · exact (M.axis_pos i).le

lemma unit_pair (i : ℕ) : S M.V (M.x i .bin 0) (M.x i .bin 1) = 1 := by
  have e : (![M.x i .bin 0, M.x i .bin 1] : Fin 2 → ℝ) = M.x i .bin :=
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
    (h : r ≤ u * S M.V (M.axis i) 1) : M.L (a * b.atPoint i .bin 1) u := by
  rw [M.fee_eq] at h
  exact (ha.mul (M.point i .bin 1)).mono ((le_mul_inv_iff₀ (M.xp i .bin 1)).mp h)

end Panel
end
end Shannon.Flower.Wide
