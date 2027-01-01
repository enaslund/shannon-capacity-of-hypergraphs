module

public import Capflower.Bounds
public import Shannon.ParityCost
public import Shannon.ParityTriangle
public import Shannon.TritLine

@[expose] public section

/-!
# The three-position comparison

In the binary cube the even arm consists of a triangle. The odd arm
consists of the full set and the three singletons. This gives an
estimate on the ratio c⁴/g involving just c and the initial slope.
-/

namespace Shannon.Capflower
open Tensor Target Axial

lemma signed_bound {T : Graph} (V : Global T) {a u v : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    Parity.width V / 2 * a + (u+v)/2 ≤ A V a u v := by
  have h := A_mix V a u v v u (1/2) (1/2) ha.le hu.le hv.le hv.le hu.le
    (by norm_num) (by norm_num) (by norm_num)
  rw [A_swap V a v u,show 1/2*u+1/2*v = (u+v)/2 by ring,
    show 1/2*v+1/2*u = (u+v)/2 by ring] at h
  have e := (endpointLaws V).signed_estimate a ((u+v)/2) ha.le (by positivity)
  unfold Parity.width Parity.slope
  rw [div_eq_mul_inv a, mul_inv] at e
  linarith only [e,h]

variable {T : Graph} (V : Global T)

/-- The even arm has value gt². The slope bounds the price of the odd arm. -/
theorem triangle {t : ℝ} (ht : 0 < t) :
    Parity.width V + 3*t + t^3/Parity.width V + V.val cap*t^2 ≤ 2*S V t 1 ^ 3 := by
  let D : Parity.Board := fun _ => ⟨false,t,ht⟩
  have h : (1:ℕ) ≠ 2 := by decide
  have X := Parity.odd_step (by decide : 0 ∉ ({1,2} : Finset ℕ))
    (Parity.two_odd V D h) (Parity.two_even V D h)
  have Y := Parity.three V D (by decide : (0:ℕ) ≠ 1) (by decide) h
  have a := (signed_bound V one_pos X.pos Y.pos).trans (Parity.close X Y)
  simp [Parity.bill, D, Parity.Site.total, Parity.Site.fee] at a
  have e := Trit.scale V (mul_pos ht ht).le 1 1 1
  rw [mul_one,show K V 1 1 1 = V.val cap from ternary.eq V ⟨0,one_pos⟩] at e
  rw [e,show t*(t*t) = t^3 by ring] at a
  linarith only [a, Parity.slope_lower V (pow_pos ht 3).le (by positivity : 0 ≤ t+t+t)]

theorem ratio {c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (capval : V.val cap = g) (base : S V (2*c) g ≤ c^3) :
    ∃ z : ℝ, 0 < z ∧ c + c/z ≤ c^4/g ∧
      3 + 2*c + z + 2*(c^4/g)/(c^3*z) ≤ (c^4/g)^2 := by
  let t := 2*c/g
  let w := Parity.width V
  have hw := Parity.width_pos V
  have ht : 0 < t := by unfold t; positivity
  have h := (Parity.slope_lower V (by positivity) hg.le).trans base
  rw [S_scale V _ _ (by positivity) hg] at base
  have b : S V t 1 ≤ c^3/g := (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact base)
  have a := (triangle V ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (ordered.lower V ![t,1] 1)) b 3) (by norm_num))
  rw [capval] at a
  refine ⟨g*w/(2*c), by unfold w; positivity, ?_, ?_⟩
  · unfold w
    convert mul_le_mul_of_nonneg_left h (div_pos hc hg).le using 1 <;> field_simp
  · unfold w
    unfold t at a
    convert mul_le_mul_of_nonneg_left a (div_pos hg (by positivity : 0 < 2*c)).le using 1 <;>
      field_simp
    ring

end Shannon.Capflower
