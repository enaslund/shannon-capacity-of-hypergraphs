module

public import Shannon.Family
public import Shannon.Slopes

/-!
# A hand bound from four labels in two P coordinates

Three branches use the same six z letters. Two tags remain for those
letters after choosing the tags on the x and y groups. The inner
two-arm price and the outer three-arm identity give the radical bound.
-/

@[expose] public section
namespace Shannon.Family
open Shannon.Tree

abbrev Tag := Digit × Digit

def last (a : Tag) := group 6 fun i => (Cell.z i,a)

def branch (a b c : Tag) :=
  signed (pair (group 3 fun i => (Cell.x i,a)) (group 3 fun i => (Cell.y i,b)))
    (last (0,0)) (last c)

def hand : Tree (Cell × Tag) :=
  let a := (0,1)
  let b := (1,2)
  let c := (2,2)
  triple (group 3 fun i => (Cell.o i,(0,0))) (branch a b c) (branch b c a) (branch c a b)

set_option maxHeartbeats 12000000 in
theorem hand_ok : hand.check (both weak (both tagTest tagTest)) := by decide +kernel

theorem hand_ineq (V : Valuation) : 3 + 6 * V.F 1 1 ≤ model.unit V * V.p^2 := by
  have h := in_product V model tagPair (fun _ => zero_le_one) (fun _ => zero_le_one) _
    hand_ok (fun x y z h => Bool.and_eq_true_iff.mpr
      ⟨(internal _ _ _).mp h.1, Bool.and_eq_true_iff.mpr ⟨tag_true h.2.1, tag_true h.2.2⟩⟩)
  have e : V.three 3 (V.F 6 6) ≤ model.unit V * tagPair.unit V := by
    norm_num [hand, branch, last, value_triple, value_signed, value_pair, value_group] at h
    exact h
  have h₆ : V.F 6 6 = 6 * V.F 1 1 := by
    simpa using V.F_gauge.scale (by norm_num : (0:ℝ) ≤ 6) 1 1
  have hp : 0 ≤ V.F 6 6 := le_trans (by norm_num : (0:ℝ) ≤ 6) (V.F_gauge.left 6 6)
  rw [V.three_identity (by norm_num) hp, h₆, tagPair, Model.prod_unit] at e
  rw [sq]
  exact e

theorem hand_sixth (V : Valuation) : 9 + 18 * Real.sqrt (2 + Real.sqrt 2) ≤ V.t^6 := by
  have h₁ := mul_le_mul_of_nonneg_right (reuse V) V.p_pos.le
  have h₂ := mul_le_mul_of_nonneg_left V.tag_bound (pow_nonneg V.t_pos.le 4)
  have h₃ : Real.sqrt (2 + Real.sqrt 2) ≤ V.F 1 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans (V.F_gauge.left 1 1), V.signed_floor⟩
  linarith only [hand_ineq V, h₁, h₂, h₃]

theorem radical :
    1.8663267 < (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6:ℝ) ∧
    (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6:ℝ) ≤ capacity Cyclic3 := by
  obtain ⟨V,hV⟩ := Valuation.realize
  have h : 0 ≤ 9 + 18 * Real.sqrt (2 + Real.sqrt 2) := by positivity
  have e := Real.rpow_inv_natCast_pow h (by decide : (6:ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at e
  rw [← hV]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
    rw [e]
    have h₂ : 1.41421356 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h₃ : 1.84775906 ≤ Real.sqrt (2 + Real.sqrt 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    linarith
  · apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) V.t_pos.le
    rw [e]
    exact hand_sixth V

end Shannon.Family
