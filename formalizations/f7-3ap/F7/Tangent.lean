module

public import F7.Expressions

/-!
# A supporting line in logarithmic coordinates

For a polynomial with nonnegative coefficients let a be its value at
the trial point, t its first variation in a logarithmic direction, and
x its value at the displaced point. We keep a free multiplier r in the
bound a(1 + log r) + t ≤ rx. The rule for multiplication then needs
only the logarithm of a product.
-/

@[expose] public section
namespace Shannon.Seven
open Real

structure Tangent (a t x : ℝ) : Prop where
  base : 0 ≤ a
  value : 0 ≤ x
  zero : a = 0 → t = 0
  pos : 0 < a → 0 < x
  bound : ∀ r : ℝ, 0 < r → a * (1 + log r) + t ≤ r * x

namespace Tangent

variable {a b s t x y : ℝ}

lemma const (ha : 0 ≤ a) : Tangent a 0 a := by
  refine ⟨ha, ha, fun _ => rfl, id, fun r hr => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) ha]

lemma term (ha : 0 < a) (hx : 0 < x) : Tangent a (a * log (x/a)) x := by
  refine ⟨ha.le, hx.le, fun h => (ha.ne' h).elim, fun _ => hx, fun r hr => ?_⟩
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (mul_pos hr (div_pos hx ha))) ha.le
  rw [log_mul hr.ne' (div_pos hx ha).ne', mul_sub,
    show a * (r * (x / a)) = r * x by field_simp] at h
  linarith

lemma add (u : Tangent a s x) (v : Tangent b t y) :
    Tangent (a+b) (s+t) (x+y) := by
  refine ⟨add_nonneg u.base v.base, add_nonneg u.value v.value, ?_, ?_, fun r hr => ?_⟩
  · intro h
    rw [u.zero (by linarith [u.base,v.base]), v.zero (by linarith [u.base,v.base]), zero_add]
  · intro h
    rcases u.base.eq_or_lt with e | e
    · exact add_pos_of_nonneg_of_pos u.value (v.pos (by linarith))
    · exact add_pos_of_pos_of_nonneg (u.pos e) v.value
  · linarith [u.bound r hr, v.bound r hr]

lemma mul (u : Tangent a s x) (v : Tangent b t y) :
    Tangent (a*b) (b*s + a*t) (x*y) := by
  refine ⟨mul_nonneg u.base v.base, mul_nonneg u.value v.value, ?_, ?_, fun r hr => ?_⟩
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · simp [u.zero h,h]
    · simp [v.zero h,h]
  · intro h
    exact mul_pos (u.pos (pos_of_mul_pos_left h v.base)) (v.pos (pos_of_mul_pos_right h u.base))
  rcases v.base.eq_or_lt with h | hb
  · rw [← h, v.zero h.symm, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
    exact mul_nonneg hr.le (mul_nonneg u.value v.value)
  have hy := v.pos hb
  have p := mul_le_mul_of_nonneg_left (u.bound _ (mul_pos hr (div_pos hy hb))) hb.le
  have q := mul_le_mul_of_nonneg_left (v.bound _ (div_pos hb hy)) u.base
  rw [log_mul hr.ne' (div_pos hy hb).ne', log_div hy.ne' hb.ne',
    show b * (r * (y / b) * x) = r * (x*y) by field_simp] at p
  rw [log_div hb.ne' hy.ne', div_mul_cancel₀ _ hy.ne'] at q
  linarith only [p,q]

lemma scale (u : Tangent a s x) (hb : 0 ≤ b) : Tangent (b*a) (b*s) (b*x) := by
  simpa using (const hb).mul u

end Tangent
end Shannon.Seven
