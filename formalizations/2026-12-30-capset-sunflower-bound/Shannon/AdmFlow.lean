module

public import Shannon.AdmSquare

@[expose] public section

/-!
# Endpoint slopes of the signed and binary prices

Write ν for the initial slope in the equal-arm direction and λ for the binary slope.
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

end Shannon.Adm
