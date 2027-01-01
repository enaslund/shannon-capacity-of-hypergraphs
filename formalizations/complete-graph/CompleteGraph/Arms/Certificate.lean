module

public import CompleteGraph.Arms.Exponential
public import CompleteGraph.Arms.Capacity

@[expose] public section

/-!
# An integer certificate for the price inequalities

The inputs are n and seven nonnegative numbers scaled by 10^17. The
log prices are −t and v. The common and side sums are at most exp a
and exp b. The output cost is at most exp x, strictly less than z.
-/

namespace Shannon.Complete.Arms.Numeric
open Real

def Valid (n s t v a b x z : ℕ) : Prop :=
  4 ≤ n ∧ 0 < s ∧ s < scale ∧ t ≤ 4*scale ∧ v ≤ 4*scale ∧
  a ≤ 4*scale ∧ b ≤ 4*scale ∧ x ≤ 4*scale ∧
  s*t ≤ (scale-s)*v ∧ s*a + (scale-s)*b ≤ scale*x ∧
  0 < lo t ∧ 0 < lo v ∧
  den * lo t + (n-1) * den^2 ≤ lo a * lo t ∧
  (n-4) * den * lo v + 2 * hi v * lo v + 2 * den^2 ≤ lo b * lo v ∧
  hi x * scale < z * den

instance (n s t v a b x z : ℕ) : Decidable (Valid n s t v a b x z) := by
  unfold Valid
  infer_instance

set_option maxRecDepth 2048 in
theorem check (n s t v a b x z : ℕ) (c : Valid n s t v a b x z) :
    k n < asReal z := by
  obtain ⟨hn,hs,hq,ht,hv,ha,hb,hx,hpay,hm,lt,lv,sm,lg,fin⟩ := c
  have hp := scale_pos
  have hd := den_pos
  have s₀ : 0 < asReal s := by unfold asReal; positivity
  have s₁ : asReal s < 1 := by
    rw [asReal,div_lt_one hp]
    exact_mod_cast hq
  have pay : 0 ≤ asReal s * (-asReal t) + (1-asReal s)*asReal v := by
    have h : (s:ℝ)*t ≤ ((scale:ℝ)-s)*v := by
      rw [← Nat.cast_sub hq.le]
      exact_mod_cast hpay
    unfold asReal
    field_simp
    linarith only [h]
  have cost : asReal s * asReal a + (1-asReal s)*asReal b ≤ asReal x := by
    have h : (s:ℝ)*a + ((scale:ℝ)-s)*b ≤ (scale:ℝ)*x := by
      rw [← Nat.cast_sub hq.le]
      exact_mod_cast hm
    unfold asReal
    field_simp
    linarith only [h]
  have nt : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have small : 1 + ((n:ℝ)-1) * exp (-asReal t) ≤ exp (asReal a) := by
    have h : (den:ℝ) * lo t + ((n:ℝ)-1) * den^2 ≤ (lo a:ℝ) * lo t := by
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)]
      exact_mod_cast sm
    rw [exp_neg]
    refine le_trans ?_ (exp_bounds a ha).1
    calc
      _ ≤ 1 + ((n:ℝ)-1) * ((lo t:ℝ)/den)⁻¹ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (inv_anti₀ (div_pos (by exact_mod_cast lt) hd) (exp_bounds t ht).1) (sub_nonneg.mpr nt))
      _ ≤ _ := by
        field_simp
        linarith only [h]
  have large : (n:ℝ) - 4 + 2*exp (asReal v) + 2*exp (-asReal v) ≤ exp (asReal b) := by
    have h : ((n:ℝ)-4) * den * lo v + 2 * (hi v:ℝ) * lo v +
        2 * (den:ℝ)^2 ≤ (lo b:ℝ) * lo v := by
      rw [show (n:ℝ)-4 = ((n-4:ℕ):ℝ) by rw [Nat.cast_sub hn,Nat.cast_ofNat]]
      exact_mod_cast lg
    rw [exp_neg]
    refine le_trans ?_ (exp_bounds b hb).1
    calc
      _ ≤ (n:ℝ) - 4 + 2*((hi v:ℝ)/den) + 2*((lo v:ℝ)/den)⁻¹ := by
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (exp_bounds v hv).2 (by norm_num))) (mul_le_mul_of_nonneg_left
          (inv_anti₀ (div_pos (by exact_mod_cast lv) hd) (exp_bounds v hv).1) (by norm_num))
      _ ≤ _ := by
        field_simp
        linarith only [h]
  refine (arm_prices hn s₀ s₁ (by unfold asReal; positivity) pay small large).trans_lt ?_
  refine ((exp_le_exp.mpr cost).trans (exp_bounds x hx).2).trans_lt ?_
  rw [asReal,div_lt_div_iff₀ hd hp]
  exact_mod_cast fin

end Shannon.Complete.Arms.Numeric
