module

public import CompleteGraph.Design
public import CompleteGraph.Profiles
public import CompleteGraph.LogBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
# Extending a finite set of binary estimates to a power law

Write the input as t = √10 exp(-x). At x = 0 the change of weight
in the ten-triple construction fixes t. In these coordinates the
change x ↦ 3x divides the cost of a lower bound by six. This is
why the critical power is log 6 / log 3.
-/

noncomputable section
namespace Shannon.Complete
open Real

namespace Growth

def δ := log 2 / log 3

def β := 1 + δ

theorem δ_pos : 0 < δ := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem δ_bounds : 0.63092975 ≤ δ ∧ δ ≤ 0.63092976 := by
  have hp : 0 < log 3 := log_pos (by norm_num)
  rw [δ,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [LogBounds.two.1,LogBounds.two.2,
    LogBounds.three.1,LogBounds.three.2]

theorem β_eq : β = log 6 / log 3 := by
  have h : (6:ℝ) = 3*2 := by norm_num
  rw [β,δ,h,log_mul (by norm_num) (by norm_num),add_div,div_self (log_pos (by norm_num)).ne']

theorem three_pow : (3:ℝ) ^ β = 6 := by
  rw [β_eq,rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ (log_pos (by norm_num)).ne',
    exp_log (by norm_num)]

def gain (x : ℝ) := log (F (exp (log 10 / 2 - x))) - (log 10 / 2 - x)

theorem gain_log {t : ℝ} (ht : 0 < t) :
    gain (log 10 / 2 - log t) = log (F t) - log t := by
  rw [gain,sub_sub_cancel,exp_log ht]

theorem triple (x : ℝ) : gain (3*x) ≤ 6 * gain x := by
  let t := exp (log 10 / 2 - x)
  have ht : 0 < t := exp_pos _
  have hs : 0 < t^3/10 := by positivity
  have ht' : log t = log 10 / 2 - x := log_exp _
  have e : 3*x = log 10 / 2 - log (t^3/10) := by
    rw [log_div (by positivity) (by norm_num),log_pow,ht']; push_cast; ring
  have hf : 0 < F (t^3/10) := hs.trans_le (le_F _)
  have h := log_le_log (by positivity) (six_step ht)
  rw [log_mul (by positivity) hf.ne',log_mul (by norm_num) (by positivity),
    log_pow,log_pow] at h
  rw [e,gain_log hs,log_div (by positivity) (by norm_num),log_pow]
  change _ ≤ 6 * (log (F t) - (log 10 / 2 - x))
  push_cast at h ⊢
  linarith only [h,ht']

theorem iterate (j : ℕ) (x : ℝ) : gain (3^j*x) ≤ 6^j * gain x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (triple _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- One interval of ratio three suffices, including its upper endpoint. -/
theorem extend {b a : ℝ} (localBound : ∀ y : ℝ, a ≤ y → y ≤ 3*a → b*y^β ≤ gain y)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 3*a) : b*x^β ≤ gain x := by
  obtain ⟨j,hl,hr⟩ := exists_nat_pow_near ((one_le_div hx).mpr hu) (by norm_num : (1:ℝ) < 3)
  rw [pow_succ'] at hr
  have lo : a ≤ 3^j*x := by linarith only [(div_lt_iff₀ hx).mp hr]
  have e : ((3:ℝ)^j) ^ β = 6^j := by
    rw [← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num),three_pow]
  have h := (localBound _ lo ((le_div_iff₀ hx).mp hl)).trans (iterate j x)
  rw [Real.mul_rpow (by positivity) hx.le,e,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Growth

open Growth

theorem Profile.gain_bound {p h : ℝ} (hp : Profile p h) (x : ℝ) :
    h + (1-p) * (x - log 10 / 2) ≤ gain x := by
  have a := hp _ (exp_pos (log 10 / 2 - x))
  rw [log_exp] at a
  unfold gain
  linarith only [a]

/-- Once a line beats a convex power at both endpoints it beats it everywhere
between them. The supporting line may change from interval to interval. -/
theorem Profile.segment {p h a b r : ℝ} (hp : Profile p h) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (left : r*a^β ≤ h + (1-p)*(a-log 10 / 2))
    (right : r*b^β ≤ h + (1-p)*(b-log 10 / 2))
    {x : ℝ} (l : a ≤ x) (u : x ≤ b) : r*x^β ≤ gain x := by
  have g := (concaveOn_id (convex_Ici (𝕜 := ℝ) (0:ℝ))).add_const (-(log 10 / 2))
  have f := (convexOn_rpow (show 1 ≤ β by unfold β; linarith [δ_pos])).smul hr
  have k := (f.sub ((g.smul (sub_nonneg.mpr hu)).add_const h)).le_max_of_mem_Icc
    ha hb (z := x) ⟨l,u⟩
  simp only [Pi.sub_apply,Pi.add_apply,id_eq,smul_eq_mul,← sub_eq_add_neg] at k
  rw [add_comm (_ * _) h,add_comm ((1-p)*(a-_)) h,add_comm ((1-p)*(b-_)) h] at k
  exact (sub_nonpos.mp (k.trans (max_le (sub_nonpos.mpr left)
    (sub_nonpos.mpr right)))).trans (hp.gain_bound x)

end Shannon.Complete
