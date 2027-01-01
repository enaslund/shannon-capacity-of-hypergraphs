module

public import CompleteGraph.Tests

@[expose] public section

/-!
# An arithmetic mean estimate for three possibly unequal slots

There are two short slots (exponent a) and one long slot (exponent b).
A fourth term charges the cost of the joint likelihood. It enters the
mean with exponent one. The normalization 2a+b=3 is convenient for cubing.
-/

noncomputable section
namespace Shannon.Complete.Trial
open Real

lemma prod_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c ≤ 3) : a*b*c ≤ 1 := by
  rw [← log_le_log_iff (by positivity) zero_lt_one,
    log_mul (by positivity) hc.ne',log_mul ha.ne' hb.ne',log_one]
  linarith [log_le_sub_one_of_pos ha,log_le_sub_one_of_pos hb,log_le_sub_one_of_pos hc]

private lemma four_le_sum {a b x y z e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+a+b = 3)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 0 < e)
    (h : 0 ≤ log e + a * log x + a * log y + b * log z) :
    4 ≤ e + a*x + a*y + b*z := by
  linarith only [hs,h,log_le_sub_one_of_pos he,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) ha,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) ha,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) hb]

lemma weighted_mean {a b t m s u v w i j k x y z r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+a+b = 3)
    (ht : 0 < t) (hm : 0 < m) (hs : 0 < s) (hs' : s^3*t = m)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hc : u^a*v^a*w^b ≤ 1)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hp : t*r^3 ≤ x^a*y^a*z^b) :
    4*r ≤ (i^a*j^a*k^b/m)*r + a*(x/i*(s/u)) + a*(y/j*(s/v)) + b*(z/k*(s/w)) := by
  rcases hr.eq_or_lt with he|hr'
  · rw [← he,mul_zero]
    positivity
  have hne := (lt_of_lt_of_le (by positivity) hp).ne'
  have hz' := hz.lt_of_ne (fun h => right_ne_zero_of_mul hne
    (by rw [← h,zero_rpow hb.ne']))
  have hxy := left_ne_zero_of_mul hne
  have hx' := hx.lt_of_ne (fun h => left_ne_zero_of_mul hxy (by rw [← h,zero_rpow ha.ne']))
  have hy' := hy.lt_of_ne (fun h => right_ne_zero_of_mul hxy (by rw [← h,zero_rpow ha.ne']))
  have g := log_le_log (by positivity) hp
  have q := log_le_log (by positivity) hc
  have h := congrArg log hs'
  have e : 4 ≤ i^a*j^a*k^b/m + a*(x/i*(s/u)/r) +
      a*(y/j*(s/v)/r) + b*(z/k*(s/w)/r) := by
    apply four_le_sum ha.le hb.le hab (by positivity) (by positivity) (by positivity)
      (by positivity)
    simp (disch := positivity) only [log_mul,log_div,log_rpow,log_pow,log_one,
      Nat.cast_ofNat] at g q h ⊢
    linarith only [g,q,h,congrArg (· * log r) hab,congrArg (· * log s) hab]
  have d := mul_le_mul_of_nonneg_right e hr
  simp only [add_mul, mul_assoc a (_ / r), mul_assoc b (_ / r), div_mul_cancel₀ _ hr'.ne'] at d
  exact d

end Shannon.Complete.Trial
