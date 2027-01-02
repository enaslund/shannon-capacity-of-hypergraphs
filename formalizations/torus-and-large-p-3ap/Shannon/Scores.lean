module

public import Shannon.Mesh
public import Shannon.Profiles

@[expose] public section

/-!
# Averaged contribution of one tested coordinate
-/

namespace Shannon.Tests
noncomputable section
open Mesh Set MeasureTheory intervalIntegral

def allow (e : ℝ) (b : Bool) (x : ℝ) : Prop :=
  if b then x < 0 ∨ e ≤ x else 0 ≤ x

instance (e x : ℝ) (b : Bool) : Decidable (allow e b x) := by unfold allow; infer_instance

def v (b : Bool) (x : ℝ) := if b = true ∧ x < 0 then x + 1 else x

def score (e u : ℝ) := max 0 (3 - 2 * (1-u) / e)

def next (e : ℝ) (b : Bool) (s x : ℝ) := s - score e (v b x)

def test (e δ : ℝ) (b : Bool) (s x : ℝ) :=
  if allow e b x then profile b (next e b s x) - δ else 0

private def scored (e δ : ℝ) (b : Bool) (s u : ℝ) := profile b (s - score e u) - δ

variable {e : ℝ} (δ : ℝ) (b : Bool) (s : ℝ)

lemma profile_comp {f : ℝ → ℝ} (hf : Measurable f) (p q : ℝ) :
    IntervalIntegrable (fun u => profile b (f u) - δ) volume p q := by
  refine (intervalIntegrable_const (c := 10+|δ|)).mono_fun
    (((profile_meas b).comp hf).sub measurable_const).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro u
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 10+|δ| by positivity)] using
    (norm_sub_le (profile b (f u)) δ).trans
      (add_le_add_left (show ‖profile b (f u)‖ ≤ 10 by simpa using profile_bound b (f u)) _)

lemma test_int (e : ℝ) : LocalInt (test e δ b s) := by
  have ht : MeasurableSet {x : ℝ | allow e b x} := by
    cases b
    · exact measurableSet_Ici
    · exact measurableSet_Iio.union measurableSet_Ici
  have hm : MeasurableSet {x : ℝ | b = true ∧ x < 0} := by
    cases b
    · simp
    · simp only [true_and]
      exact measurableSet_Iio (a := (0 : ℝ))
  have hv : Measurable (v b) :=
    Measurable.ite hm
      (measurable_id.add_const 1) measurable_id
  have hs : Measurable (next e b s) := by unfold next score; fun_prop
  intro p q
  rw [intervalIntegrable_iff]
  convert (intervalIntegrable_iff.mp (profile_comp δ b hs p q)).indicator ht using 1
  ext u
  simp only [test, Set.indicator, Set.mem_ofPred_eq]

private lemma tail (he : 0 < e) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1.5) :
    (∫ u in 1-w*e..1, scored e δ b s u) =
      e/2 * ((∫ r in s-3..s-3+2*w, profile b r) - 2*w*δ) := by
  let F := fun r => profile b r - δ
  trans ∫ u in 1-w*e..1, F (s-3 + (2/e) * (1-u))
  · refine integral_congr_Ioo_of_le (by nlinarith) fun x hx => ?_
    have h : 0 ≤ 3 - 2*(1-x)/e := by
      rw [sub_nonneg,div_le_iff₀ he]
      nlinarith [hx.1]
    unfold scored score F
    rw [max_eq_right h]
    congr 2
    ring
  · rw [integral_comp_sub_left (fun x => F (s-3 + (2/e) * x)),
      integral_comp_mul_left (fun x => F (s-3 + x)) (by positivity),
      integral_comp_add_left, smul_eq_mul, inv_div,
      show s-3+2/e*(1-1) = s-3 by ring,
      show s-3+2/e*(1-(1-w*e)) = s-3+2*w by field_simp; ring]
    unfold F
    rw [integral_sub (profile_int b _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

private lemma main_part (he : 0 < e) (a : ℝ) (ha : a ≤ 1-1.5*e) :
    (∫ u in a..1, scored e δ b s u) =
      (1-1.5*e-a) * (profile b s - δ) + e/2 * ((∫ r in s-3..s, profile b r) - 3*δ) := by
  have h : LocalInt (scored e δ b s) :=
    profile_comp δ b (f := fun u => s - score e u) (by unfold score; fun_prop)
  rw [← integral_add_adjacent_intervals (h a (1-1.5*e)) (h _ _),
    tail δ b s he (by norm_num) le_rfl, show s-3+2*1.5 = s by ring]
  rw [integral_congr_Ioo_of_le (g := fun _ => profile b s - δ) ha ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  · ring
  intro x hx
  unfold scored score
  rw [max_eq_left, sub_zero]
  rw [sub_nonpos, le_div_iff₀ he]
  linarith [hx.2]

def payment (e δ : ℝ) (b : Bool) (s : ℝ) :=
  (1-(1.5+left b)*e) * profile b s + e*hits b s - δ

lemma average (he : 0 < e) (he' : e ≤ 0.4) :
    (∫ x in -e..1, test e δ b s x) = payment e δ b s := by
  have h := test_int δ b s e
  rw [← integral_add_adjacent_intervals (h (-e) 0) (h _ _)]
  cases b
  · rw [integral_congr_Ioo_of_le (g := fun _ => 0) (neg_nonpos.mpr he.le)
      (fun x hx => by simp [test,allow,not_le.mpr hx.2]),
      integral_congr_Ioo_of_le (g := scored e δ false s) zero_le_one
        (fun x hx => by simp [test,allow,hx.1.le,next,v,scored]),
      main_part δ false s he _ (by linarith), intervalIntegral.integral_const]
    simp [payment,left,hits]
    ring
  · rw [← integral_add_adjacent_intervals (h 0 e) (h _ _)]
    rw [integral_congr_Ioo_of_le (g := fun u => scored e δ true s (u+1)) (neg_nonpos.mpr he.le)
      (fun x hx => by simp [test,allow,hx.2,next,v,scored]),
      integral_congr_Ioo_of_le (g := fun _ => 0) he.le
        (fun x hx => by simp [test,allow,not_le.mpr hx.2,not_lt.mpr hx.1.le]),
      integral_congr_Ioo_of_le (g := scored e δ true s) (show e ≤ 1 by linarith)
        (fun x hx => by simp [test,allow,hx.1.le,next,v,scored,not_lt.mpr (he.trans hx.1).le]),
      main_part δ true s he _ (by linarith), intervalIntegral.integral_const,
      integral_comp_add_right,show -e+1 = 1-1*e by ring, zero_add,
      tail δ true s he zero_le_one (by norm_num), show s-3+2*1 = s-1 by ring]
    simp [payment,left,hits]
    ring

def active (b : Bool) (x : ℝ) : Prop := 0 ≤ x ∧ x < count b

def shrink (e : ℝ) := (1+1000000000*e) / (1+1000000000*e+0.091*e)

lemma improvement (he : 0 < e) {x : ℝ} {r : Bool} (h : active r x) (δ : ℝ) :
    (profile r x - δ * shrink e) * (1+1000000000*e+0.091*e) ≤
      (profile r (x + drift x) - δ) * (1000000000*e) + payment e δ r x := by
  have hf := profile_step r h.1 h.2
  unfold payment shrink
  rw [sub_mul, mul_assoc δ, div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hf he.le]

end
end Shannon.Tests
