module

public import Shannon.AdmSquare

@[expose] public section

/-!
# A discrete comparison for the signed square

Write ν for the initial slope in the equal-arm direction and λ for the
binary slope. Convexity permits a backwards step with a price loss 1−h.
The step uses the larger endpoint to bound its own increment. In particular
the proof avoids any smoothness assumption or matrix exponential.
-/

noncomputable section
namespace Shannon.Adm

open Tensor Six Target

variable (V : Global adm)

abbrev lam := EndpointLaws.slope (S V)

def secants : Set ℝ :=
  {r | ∃ t : ℝ, 0 < t ∧ r = (A V 1 t t - 1)/t}

def nu : ℝ := sInf (secants V)

lemma lam_le : lam V ≤ nu V := by
  refine le_csInf (show (secants V).Nonempty from ⟨_, 1, zero_lt_one, rfl⟩) ?_
  rintro _ ⟨t,ht,rfl⟩
  rw [le_div_iff₀ ht]
  unfold lam
  linarith [binary_face V t 1 ht,(endpointLaws V).sun_estimate t 1 ht.le zero_le_one]

lemma nu_secant (t : ℝ) (ht : 0 < t) : nu V ≤ (A V 1 t t - 1)/t := by
  apply csInf_le _ (show (A V 1 t t - 1)/t ∈ secants V from ⟨t,ht,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (Target.signed.lower V ![1,u,u] 0)) hu.le

lemma nu_upper : nu V ≤ capacity (Ak 2) - 1 := by
  simpa [exact_unit] using nu_secant V 1 zero_lt_one

lemma lam_pos : 0 < lam V :=
  lt_of_lt_of_le (by norm_num) (endpointLaws V).slope_lower

lemma nu_pos : 0 < nu V := (lam_pos V).trans_le (lam_le V)

lemma nu_estimate {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + nu V * ((b+c)/2) ≤ A V a b c := by
  have ht : 0 < ((b+c)/2) / a := by positivity
  have hs : A V a ((b+c)/2) ((b+c)/2) =
      a * A V 1 (((b+c)/2)/a) (((b+c)/2)/a) := by
    rw [A,A,← Target.signed.scale V _ ha.le]
    apply congrArg (Target.signed.price V)
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ ha.ne']
  have h := (le_div_iff₀ ht).mp (nu_secant V _ ht)
  rw [← mul_div_assoc,div_le_iff₀ ha] at h
  have m := (endpointLaws V).average a b c ha.le hb.le hc.le
  rw [hs] at m
  linarith

lemma gain {t y z : ℝ} (ht : 0 < t) (hy : 0 < y) (hz : 0 < z) :
    A V 1 (y + t*(1 + nu V*((y+z)/2))) (z + t*(1 + lam V*y)) ≤
      A V 1 t t * A V 1 y z := by
  have hn := nu_pos V
  have hl := lam_pos V
  refine le_trans ?_ (square V t t 1 y z ht ht zero_lt_one hy hz)
  refine A_mono V _ _ _ _ _ zero_le_one (by positivity) (by positivity) ?_ ?_
  · linarith only [nu_estimate V (a := y+t*1) (by positivity) (mul_pos ht hy) (mul_pos ht hz)]
  · unfold lam
    linarith only [(endpointLaws V).sun_estimate (t*y) (z+t*1) (by positivity) (by positivity)]

set_option maxHeartbeats 500000 in
theorem backward {y z b c h v : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 < h) (hv : nu V ≤ v)
    (h₁ : y - b ≤ h*(1/v + (y+z)/2))
    (h₂ : z - c ≤ h*((1 + lam V*y)/v)) :
    (1-h)*A V 1 y z ≤ A V 1 b c := by
  let f := A V 1 y z
  let g := A V 1 b c
  have hf : 0 < f := zero_lt_one.trans_le (Target.signed.lower V ![1,y,z] 0)
  have hn := nu_pos V
  have hl := lam_pos V
  have hv' := hn.trans_le hv
  have h₃ : (y-b)*nu V ≤ h * (1 + nu V*((y+z)/2)) := by
    have he := mul_le_mul_of_nonneg_left ((div_le_one hv').mpr hv) hh.le
    rw [← mul_one_div (nu V) v] at he
    linarith only [he,mul_le_mul_of_nonneg_right h₁ hn.le]
  have h₄ : (z-c)*nu V ≤ h * (1 + lam V*y) := by
    have he := mul_le_mul_of_nonneg_left ((div_le_one hv').mpr hv)
      (show 0 ≤ h*(1+lam V*y) by positivity)
    rw [← mul_one_div (nu V) v] at he
    rw [← mul_one_div (1+lam V*y) v] at h₂
    linarith only [he,mul_le_mul_of_nonneg_right h₂ hn.le]
  have hbnd : (nu V*(f-g))/(h*f) ≤ nu V := by
    refine le_csInf (show (secants V).Nonempty from ⟨_, 1, zero_lt_one, rfl⟩) ?_
    rintro _ ⟨t,ht,rfl⟩
    let d := h + t*nu V
    have hd : 0 < d := by unfold d; positivity
    have mix : A V 1 y z ≤ t*nu V/d * g + h/d * (A V 1 t t*f) := by
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gain V ht hy hz)
        (div_nonneg hh.le hd.le)))
      refine le_trans ?_ (A_mix V _ _ _ _ _ _ _ zero_le_one hb hc
        (by positivity) (by positivity) (by positivity) (by positivity) ?_)
      · apply A_mono V _ _ _ _ _ zero_le_one hy.le hz.le
        · field_simp
          unfold d
          linarith only [mul_le_mul_of_nonneg_left h₃ ht.le]
        · field_simp
          unfold d
          linarith only [mul_le_mul_of_nonneg_left h₄ ht.le]
      · rw [← add_div,add_comm,div_self hd.ne']
    rw [div_le_div_iff₀ (by positivity) ht]
    field_simp at mix
    change nu V * (f-g) * t ≤ _
    change f*d ≤ _ at mix
    unfold d at mix
    linarith only [mix]
  rw [div_le_iff₀ (by positivity)] at hbnd
  change (1-h)*f ≤ g
  apply le_of_mul_le_mul_left _ hn
  linarith only [hbnd]

end Shannon.Adm
