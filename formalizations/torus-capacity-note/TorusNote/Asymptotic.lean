module

public import TorusNote.Integer
public import Shannon.BehrendLimit
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

@[expose] public section

/-!
## The optimized integer estimate

The real-valued limsup in Lean uses a conditionally complete order.
We give the boundedness proof explicitly, then deduce a bound with
multiplicative constant one for every sufficiently large N.
-/

noncomputable section
namespace TorusNote
open Shannon Real Filter

theorem coefficient_half : coefficient (1/2) = 2*√2 := by
  rw [coefficient,show (1:ℝ)/(1/2) = 2 by norm_num,logb_self_eq_one (by norm_num),mul_one,
    show (8:ℝ) = 2^2 * 2 by norm_num,sqrt_mul (by norm_num),sqrt_sq (by norm_num)]

theorem coefficient_improves {a : ℝ} (ha : 1/2 < a) (hu : a ≤ 1) :
    coefficient a < 2*√2 := by
  rw [← coefficient_half,coefficient,coefficient]
  have hp : 0 < a := lt_trans (by norm_num) ha
  apply sqrt_lt_sqrt (mul_nonneg (by norm_num)
    (logb_nonneg (by norm_num) ((one_le_div hp).mpr hu)))
  exact mul_lt_mul_of_pos_left (logb_lt_logb (by norm_num) (by positivity)
    (one_div_lt_one_div_of_lt (by norm_num) ha)) (by norm_num)

theorem integer_limsup :
    limsup (fun N : ℕ => logb 2 ((N:ℝ)/rothNumberNat N) / √(logb 2 N)) atTop ≤
      coefficient cT := behrend_limit

/-- Mathlib's coarser Behrend bound suffices for boundedness. -/
lemma loss_bounded : IsBoundedUnder (· ≤ ·) atTop loss := by
  refine isBoundedUnder_of_eventually_le (a := 4 * √(log 2) / log 2) ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans hn
  have hb := Behrend.roth_lower_bound (N := N)
  have hp := mul_pos hn' (exp_pos (-4 * √(log N)))
  have hr := hp.trans_le hb
  have hl := Real.log_le_log hp hb
  rw [Real.log_mul hn'.ne' (exp_pos _).ne',log_exp] at hl
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hs := logb_pos (by norm_num : (1:ℝ) < 2) hn
  rw [loss,div_le_iff₀ (sqrt_pos.mpr hs), logb, log_div hn'.ne' hr.ne',
    div_mul_eq_mul_div,div_le_div_iff_of_pos_right h2,mul_assoc,← sqrt_mul h2.le]
  rw [show log 2 * logb 2 N = log N by rw [logb,mul_div_cancel₀ _ h2.ne']]
  linarith

theorem behrend_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ) * (2:ℝ) ^ (-((coefficient cT + ε) * √(logb 2 N))) ≤ rothNumberNat N := by
  have hlim : limsup loss atTop < coefficient cT + ε :=
    lt_of_le_of_lt integer_limsup (lt_add_of_pos_right _ hε)
  filter_upwards [eventually_gt_atTop 1, eventually_lt_of_limsup_lt hlim loss_bounded]
    with N hN h
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans hn
  have hr : 0 < (rothNumberNat N : ℝ) :=
    (mul_pos hn' (exp_pos _)).trans_le Behrend.roth_lower_bound
  have hs := logb_pos (by norm_num : (1:ℝ) < 2) hn
  rw [loss,div_lt_iff₀ (sqrt_pos.mpr hs)] at h
  have hu := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (div_pos hn' hr)).mp h.le
  rw [div_le_iff₀ hr] at hu
  rw [rpow_neg (by norm_num),← div_eq_mul_inv,div_le_iff₀ (by positivity),
    mul_comm (rothNumberNat N : ℝ)]
  exact hu

end TorusNote
