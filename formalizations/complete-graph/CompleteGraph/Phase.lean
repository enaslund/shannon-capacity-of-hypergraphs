module

public import CompleteGraph.General
public import CompleteGraph.Families

@[expose] public section

/-!
# The scale of the gap to √10

Either the gain dominates arbitrarily large multiples of x^β near
zero, or it is at most a fixed multiple of x^β on the whole positive
axis. In the second case the singleton embedding forces a matching
lower bound on the logarithmic gap of the complete graphs.
-/

noncomputable section
namespace Shannon.Complete.Growth
open Real Filter

def p := log 3 / log 2

theorem p_pos : 0 < p := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem p_delta : p * δ = 1 := by
  unfold p δ
  rw [div_mul_div_cancel₀ (log_pos (by norm_num : (1:ℝ) < 2)).ne',
    div_self (log_pos (by norm_num)).ne']

/-- L is nondecreasing because (F(t)−t)/t is nonincreasing. -/
theorem gain_mono : Monotone gain := by
  intro x y h
  let a := exp (log 10 / 2 - y)
  let b := exp (log 10 / 2 - x)
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hab : a ≤ b := exp_le_exp.mpr (sub_le_sub_left h _)
  have hr : F b / b ≤ F a / a := by
    rw [div_le_div_iff₀ hb ha]
    linarith only [mul_le_mul_of_nonneg_right (F_incr ha.le hab) ha.le,
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_F a))]
  have fa := ha.trans_le (le_F a)
  have fb := hb.trans_le (le_F b)
  have e := log_le_log (div_pos fb hb) hr
  rw [log_div fb.ne' hb.ne',log_div fa.ne' ha.ne'] at e
  simpa only [a,b,log_exp,gain] using e

def Fast : Prop := ∀ r : ℝ, 0 < r → ∃ a : ℝ, 0 < a ∧ Envelope r a

theorem bounded_gain (h : ¬ Fast) : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x → gain x ≤ B*x^β := by
  unfold Fast Envelope at h
  push Not at h
  obtain ⟨r,hr,small⟩ := h
  refine ⟨6*r,by positivity,fun x hx => ?_⟩
  obtain ⟨y,hy,hyx,hg⟩ := small x hx
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near ((one_le_div hy).mpr hyx) (by norm_num : (1:ℝ) < 3)
  have hi := (gain_mono ((div_lt_iff₀ hy).mp hu).le).trans (iterate (j+1) y)
  have g : ((3:ℝ)^j)^β = 6^j := by
    rw [← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num),three_pow]
  refine hi.trans ((mul_le_mul_of_nonneg_left hg.le (by positivity : 0 ≤ (6:ℝ)^(j+1))).trans ?_)
  have hp : 0 ≤ β := add_nonneg zero_le_one δ_pos.le
  have m := rpow_le_rpow (by positivity) ((le_div_iff₀ hy).mp hl) hp
  rw [mul_rpow (by positivity) hy.le,g] at m
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 6*r)]

/-- The singleton embedding at t = √10 exp(−x). -/
theorem units_gap (n : ℕ) [NeZero n] (x : ℝ) :
    x - n*gain x ≤ deficit n := by
  let t := exp (log 10 / 2 - x)
  have ht : 0 < t := exp_pos _
  have e := log_le_log (mul_pos (pow_pos ht (n-1)) (k_pos n)) (units n ht)
  rw [log_mul (pow_pos ht _).ne' (k_pos n).ne',log_pow,log_pow,
    Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one] at e
  rw [show log t = log 10 / 2 - x from log_exp _] at e
  unfold gain deficit
  unfold t at e
  linarith only [e]

theorem slow (h : ¬Fast) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n → a ≤ (n:ℝ)^p * deficit n := by
  obtain ⟨B,hB,estimate⟩ := bounded_gain h
  let b := 1/(2*B)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b^p/2,by positivity,fun n hn => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let x := (b/(n:ℝ))^p
  have hx : 0 < x := by unfold x; positivity
  have e : x^δ = b/n := by
    rw [show x = (b/(n:ℝ))^p from rfl,← rpow_mul (by positivity),p_delta,rpow_one]
  have v : (n:ℝ) * (B*x^β) = x/2 := by
    rw [β,rpow_add hx,rpow_one,e]
    unfold b
    field_simp
  have l : x/2 ≤ deficit n := by
    linarith only [units_gap n x,mul_le_mul_of_nonneg_left (estimate x hx) hp.le,v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (rpow_pos_of_pos hp _).le)
  unfold x
  rw [div_rpow hb.le hp.le]
  have hnp : 0 < (n:ℝ)^p := by positivity
  exact le_of_eq (by field_simp)

theorem compare (n : ℕ) [NeZero n] : deficit n ≤ orderedDeficit n :=
  sub_le_sub_left (log_le_log (o_pos n) (o_le_k n)) _

theorem deficit_pos (hc : c₃ = (↑(√10) : EReal)) (n : ℕ) [NeZero n] :
    0 < deficit n := by
  have h : k n < √10 := EReal.coe_lt_coe_iff.mp ((k_lt_c₃ n).trans_eq hc)
  have e := log_lt_log (k_pos _) h
  rw [log_sqrt (by norm_num)] at e
  exact sub_pos.mpr e

theorem tends_zero (hc : c₃ = (↑(√10) : EReal)) :
    Tendsto orderedDeficit atTop (nhds 0) := by
  have ht : Tendsto o atTop (nhds (√10)) :=
    EReal.tendsto_coe.mp (hc ▸ tendsto_o :
      Tendsto (fun n => (o n : EReal)) atTop (nhds (↑(√10) : EReal)))
  have m := (tendsto_const_nhds (x := log 10 / 2)).sub (ht.log (by positivity))
  rw [log_sqrt (by norm_num),sub_self] at m
  exact m

theorem fast_ordered (hc : c₃ = (↑(√10) : EReal)) (h : Fast) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * orderedDeficit n) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact hb.trans (mul_pos (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
      ((deficit_pos hc _).trans_le (compare _)))
  intro ε he
  have hd := δ_pos
  let r := 2*ε^(-δ)/δ
  obtain ⟨a,ha,law⟩ := h r (by unfold r; positivity)
  obtain ⟨m,hm,seed⟩ := ((eventually_gt_atTop 0).and
    ((tends_zero hc).eventually_lt_const ha)).exists
  filter_upwards [eventually_ge_atTop (2*m)] with n hn
  have : NeZero n := ⟨by omega⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ep := rpow_pos_of_pos he (-δ)
  have pos := (deficit_pos hc n).trans_le (compare n)
  have acc := law.accumulate_for orderedDeficit ordered_anti ordered_decrease
    hm (by omega : m ≤ n) seed le_rfl pos
  have hm' : 2*(m:ℝ) ≤ n := by exact_mod_cast hn
  have s : ε^(-δ)*n < (orderedDeficit n)^(-δ) := by
    refine lt_of_le_of_lt ?_ acc
    unfold r
    rw [div_mul_cancel₀ _ hd.ne']
    linarith only [mul_le_mul_of_nonneg_left hm' ep.le,rpow_pos_of_pos ha (-δ)]
  apply (rpow_lt_rpow_iff_of_neg he (mul_pos (rpow_pos_of_pos np p) pos)
    (neg_neg_of_pos hd)).mp
  rw [mul_rpow (by positivity) pos.le,← rpow_mul np.le,mul_neg,p_delta,
    rpow_neg np.le,rpow_one,inv_mul_eq_div,lt_div_iff₀ np]
  exact s

theorem phase_bound {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^p * orderedDeficit n < 9.6065 := by
  have : NeZero n := ⟨hn.ne'⟩
  have u := lower_ordered hn
  rw [neg_mul,ordered_lower_iff, rpow_neg (Nat.cast_nonneg n),← div_eq_mul_inv] at u
  rw [mul_comm]
  exact (lt_div_iff₀ (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp u

end Shannon.Complete.Growth

namespace Shannon.Complete
open Real Filter Growth

/-- If the uniform constant is greater than √10, both capacities
eventually exceed that benchmark. -/
theorem eventually_above_sqrt_ten (hc : (↑(√10) : EReal) < c₃) :
    ∀ᶠ n : ℕ in atTop, √10 < o n ∧ √10 < k n := by
  filter_upwards [eventually_gt_atTop 0,tendsto_o.eventually_const_lt hc] with n hn h
  have : NeZero n := ⟨hn.ne'⟩
  have he := EReal.coe_lt_coe_iff.mp h
  exact ⟨he,he.trans_le (o_le_k n)⟩

/-- If c₃ = √10 the two logarithmic gaps are either both little-o of
n^(−log₂ 3), or both of order n^(−log₂ 3). The second case includes
an explicit upper constant, with the lower constant possibly unknown. -/
theorem gap_dichotomy (hc : c₃ = (↑(√10) : EReal)) :
    (Tendsto (fun n : ℕ => (n:ℝ)^p * deficit n) atTop (nhds 0) ∧
     Tendsto (fun n : ℕ => (n:ℝ)^p * orderedDeficit n) atTop (nhds 0)) ∨
    (∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n →
      a ≤ (n:ℝ)^p * deficit n ∧
      (n:ℝ)^p * deficit n ≤ (n:ℝ)^p * orderedDeficit n ∧
      (n:ℝ)^p * orderedDeficit n < 9.6065) := by
  have cmp (n : ℕ) [NeZero n] := mul_le_mul_of_nonneg_left (Growth.compare n)
    (rpow_nonneg (Nat.cast_nonneg n) p)
  by_cases h : Fast
  · have ht := fast_ordered hc h
    refine Or.inl ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_,ht⟩
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : NeZero n := ⟨hn.ne'⟩
      exact mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _) (deficit_pos hc n).le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact cmp n
  · obtain ⟨a,ha,hg⟩ := slow h
    refine Or.inr ⟨a,ha,fun n hn => ?_⟩
    have : NeZero n := ⟨hn.ne'⟩
    exact ⟨hg n hn,cmp n,phase_bound hn⟩

end Shannon.Complete
