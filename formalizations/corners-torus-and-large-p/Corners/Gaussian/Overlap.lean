module

public import Corners.Gaussian.Signal

/-!
# Parity overlap

Only the two adjacent lifts are needed. The amplitude is twice the
conditional mass of the opposite lift in that pair.
-/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Set Real

def amp (P v x : ℝ) :=
  if |x| ∈ Ioo 0 P then
    2*gaussian v (P-|x|) / (gaussian v x + gaussian v (P-|x|)) else 0

def cross (P v x : ℝ) :=
  4*gaussian v x*gaussian v (x-P) / (gaussian v x + gaussian v (x-P))

def overlap (P v : ℝ) := ∫ x in (0:ℝ)..P, cross P v x

variable {v P : ℝ}

lemma amp_range (hv : 0 < v) (P x : ℝ) : amp P v x ∈ Icc (0:ℝ) 2 := by
  unfold amp
  split
  · have := (bell hv).pos x
    have := (bell hv).pos (P-|x|)
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · exact ⟨le_rfl,by norm_num⟩

lemma amp_zero {x : ℝ} (h : x ∉ Ioo 0 P) (k : x ∉ Ioo (-P) 0) : amp P v x = 0 := by
  unfold amp
  refine ite_eq_right fun he => ?_
  rcases le_or_gt 0 x with hx|hx
  · rw [abs_of_nonneg hx] at he
    exact h he
  · rw [abs_of_neg hx] at he
    exact k ⟨by linarith [he.2],hx⟩

@[fun_prop] lemma amp_meas (P v) : Measurable (amp P v) := by
  unfold amp
  apply Measurable.ite (measurableSet_Ioo.preimage (continuous_abs.measurable))
  · have := (gaussian_cont v).measurable
    fun_prop
  · exact measurable_const

lemma amp_pair {x : ℝ} (h : x ∈ Ioo 0 P) (v) :
    amp P v x = 2*gaussian v (x-P)/(gaussian v x+gaussian v (x-P)) ∧
    amp P v (x-P) = 2*gaussian v x/(gaussian v x+gaussian v (x-P)) := by
  have hi : P-x ∈ Ioo 0 P := ⟨by linarith [h.2],by linarith [h.1]⟩
  have e : gaussian v (P-x) = gaussian v (x-P) := by rw [← neg_sub, even]
  simp only [amp,abs_of_pos h.1,abs_of_neg (sub_neg.mpr h.2),neg_sub,h,hi,ite_true,
    sub_sub_cancel,e,add_comm (gaussian v (x-P)),and_self]

lemma amp_compl (hv : 0 < v) {x : ℝ} (h : x ∈ Ioo 0 P) :
    amp P v x + amp P v (x-P) = 2 ∧
      gaussian v x * amp P v x = gaussian v (x-P) * amp P v (x-P) := by
  obtain ⟨ha,hb⟩ := amp_pair h v
  have := (bell hv).pos x
  have := (bell hv).pos (x-P)
  rw [ha,hb]
  constructor <;> field_simp; ring

@[fun_prop] lemma cross_cont (hv : 0 < v) (P) : Continuous (cross P v) := by
  unfold cross
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun x => (add_pos ((bell hv).pos _) ((bell hv).pos _)).ne'

lemma paired_integral (hp : 0 < P) {F : ℝ → ℝ} (hf : Integrable F)
    (hz : ∀ x, x ∉ Ioo 0 P → x ∉ Ioo (-P) 0 → F x = 0) :
    (∫ x, F x) = ∫ x in Ioo (0:ℝ) P, F x + F (x-P) := by
  let A := Ioo (0:ℝ) P ∪ Ioo (-P) 0
  have he : A.indicator F = F := by
    ext x
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
    exact (indicator_of_notMem h _).trans
      (hz x (fun k => h (Or.inl k)) (fun k => h (Or.inr k))).symm
  have ht : (∫ x in Ioo (0:ℝ) P, F (x-P)) = ∫ x in Ioo (-P) (0:ℝ), F x := by
    rw [restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le hp.le,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hp.le),
      intervalIntegral.integral_comp_sub_right F,zero_sub,sub_self]
  have hd : Disjoint (Ioo (0:ℝ) P) (Ioo (-P) 0) :=
    disjoint_left.mpr fun x h h' => h.1.not_ge h'.2.le
  exact calc
    _ = ∫ x in A, F x := by rw [← integral_indicator (measurableSet_Ioo.union measurableSet_Ioo),he]
    _ = _ := by
      rw [integral_add hf.integrableOn (hf.comp_sub_right P).integrableOn,ht]
      exact setIntegral_union hd measurableSet_Ioo hf.integrableOn hf.integrableOn

lemma amp_moment (hp : 0 < P) (hv : 0 < v) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∫ x, amp P v x ^ k ∂normal v) = overlap P v := by
  have hi : Integrable (fun x => gaussian v x * amp P v x ^ k) :=
    (bell hv).int.mul_bdd (by fun_prop) (ae_of_all _ fun x => by
      rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (amp_range hv P x).1]
      exact pow_le_pow_left₀ (amp_range hv P x).1 (amp_range hv P x).2 k)
  rw [normal_integral hv,paired_integral hp hi,overlap,intervalIntegral.integral_of_le hp.le,
    ← restrict_Ioo_eq_restrict_Ioc]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    obtain ⟨ha,hb⟩ := amp_pair hx v
    have := (bell hv).pos x
    have := (bell hv).pos (x-P)
    dsimp only [cross]
    rw [ha,hb]
    rcases hk with rfl|rfl <;> field_simp <;> ring
  · intro x h h'
    rw [amp_zero h h',zero_pow (by omega),mul_zero]

lemma mean_amp (hp : 0 < P) (hv : 0 < v) :
    (∫ x, amp P v x ∂normal v) = overlap P v := by
  simpa using amp_moment hp hv 1 (Or.inl rfl)

lemma overlap_lower (hp : 0 < P) (hv : 0 < v) :
    4 * (∫ x in P/2..P, gaussian v x) ≤ overlap P v := by
  have he (x) : cross P v (P-x) = cross P v x := by
    unfold cross
    rw [show P-x-P = -x by ring,even,← neg_sub x P,even]
    ring
  have hf := cross_cont hv P
  have e : (∫ x in (0:ℝ)..P/2, cross P v x) = ∫ x in P/2..P, cross P v x := by
    have h := intervalIntegral.integral_comp_sub_left (a := P/2) (b := P) (cross P v) P
    simp_rw [he,sub_self,show P-P/2 = P/2 by ring] at h
    exact h.symm
  have h : (∫ x in P/2..P, 2*gaussian v x) ≤ ∫ x in P/2..P, cross P v x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul (gaussian_cont v)).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro x hx
    have h := (bell hv).dec (x-P) x (by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)]
      linarith [hx.1])
    have := (bell hv).pos x
    have := (bell hv).pos (x-P)
    change 2 * gaussian v x ≤ cross P v x
    unfold cross
    field_simp
    linarith
  rw [intervalIntegral.integral_const_mul] at h
  rw [overlap,← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (P/2))
    (hf.intervalIntegrable _ P),e]
  linarith

lemma tail_pos (hp : 0 < P) (hv : 0 < v) :
    0 < ∫ x in P/2..P, gaussian v x :=
  intervalIntegral.integral_pos (by linarith) (gaussian_cont _).continuousOn
    (fun x _ => ((bell hv).pos x).le) ⟨P,⟨by linarith,le_rfl⟩,(bell hv).pos _⟩

end Corners.Gauss
