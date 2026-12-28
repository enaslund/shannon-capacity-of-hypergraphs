module

public import Shannon.ParityStep
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# The cost of a block of small ordered positions

The normalized forward secants converge to one. Thus n ordered
positions with doubled mass proportional to 1/n have a prescribed
limiting cost. We use only convexity at zero.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Six Filter
open scoped Topology

variable {T : Graph} (V : Global T)

def slope := EndpointLaws.slope (S V)
def width := (slope V)⁻¹

lemma slope_pos : 0 < slope V :=
  lt_of_lt_of_le (by norm_num) (endpointLaws V).slope_lower

lemma width_pos : 0 < width V := inv_pos.mpr (slope_pos V)

lemma width_bounds : 1 ≤ width V ∧ width V ≤ 2 := by
  rw [width,le_inv_comm₀ zero_lt_one (slope_pos V),inv_one,
    inv_le_comm₀ (slope_pos V) (by norm_num)]
  rw [← one_div]
  exact ⟨(endpointLaws V).slope_upper,(endpointLaws V).slope_lower⟩

lemma slope_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + a / width V ≤ S V a b := by
  rw [width,div_inv_eq_mul,mul_comm]
  exact (endpointLaws V).sun_estimate a b ha hb

private lemma chord {u t : ℝ} (hu : 0 < u) (hut : u ≤ t) :
    (S V u 1 - 1)/u ≤ (S V t 1 - 1)/t := by
  have ht := hu.trans_le hut
  have h₀ : S V 0 1 ≤ 1 := by
    have h := ordered.upper V (w := ![(0:ℝ),1]) (by intro i; fin_cases i <;> norm_num)
    simpa [Fin.sum_univ_two,S] using h
  have hn := sub_nonneg.mpr ((div_le_one ht).mpr hut)
  have h : S V u 1 ≤ (u/t)*S V t 1 + (1-u/t)*S V 0 1 := by
    apply ordered.mix V _ _ (div_pos hu ht).le hn
    · intro i
      fin_cases i <;> simp [div_mul_cancel₀ _ ht.ne']
    · intro i
      fin_cases i <;> simp [ht.le]
    · intro i
      fin_cases i <;> simp
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hn))
  rw [div_le_div_iff₀ hu ht]
  field_simp at h'
  linarith

private lemma secant {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => (S V (u n) 1-1)/u n) atTop (𝓝 (slope V)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hp] with n hn
    refine ha.trans_le ((le_div_iff₀ hn).mpr ?_)
    linarith only [show 1 + slope V * u n ≤ S V (u n) 1 from
      (endpointLaws V).sun_estimate _ _ hn.le zero_le_one]
  · intro a ha
    obtain ⟨_,⟨t,ht,rfl⟩,e⟩ := exists_lt_of_csInf_lt
      (show (EndpointLaws.slopes (S V)).Nonempty from ⟨_,1,zero_lt_one,rfl⟩) ha
    filter_upwards [hp,hu.eventually (gt_mem_nhds ht)] with n hn h
    exact (chord V hn h.le).trans_lt e

/-- One block has attenuation q. Each block uses the same number of sites. -/
structure Block where
  q : ℝ
  pos : 0 < q
  lt : q < 1

namespace Block
variable (B : Block)

def step (n : ℕ) := -Real.log B.q / n
def ratio (n : ℕ) := B.step n * width V

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < B.step n :=
  div_pos (neg_pos.mpr (Real.log_neg B.pos B.lt)) (by positivity)

lemma plus : Tendsto (fun n => (1 + B.step n)^n) atTop (𝓝 B.q⁻¹) := by
  simpa only [step,Real.exp_neg,Real.exp_log B.pos] using
    Real.tendsto_one_add_div_pow_exp (-Real.log B.q)

lemma minus : Tendsto (fun n => (1 - B.step n)^n) atTop (𝓝 B.q) := by
  simpa only [step,neg_div,sub_neg_eq_add,Real.exp_log B.pos] using
    Real.tendsto_one_add_div_pow_exp (Real.log B.q)

lemma cost : Tendsto (fun n => (S V (B.ratio V n) 1)^n) atTop (𝓝 B.q⁻¹) := by
  have h₁ : Tendsto (B.ratio V) atTop (𝓝 0) := by
    unfold ratio step
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (-Real.log B.q)).mul_const (width V)
  have h₂ : ∀ᶠ n in atTop, 0 < B.ratio V n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (B.step_pos hn) (width_pos V)
  have h : Tendsto (fun n : ℕ => n * (S V (B.ratio V n) 1-1)) atTop (𝓝 (-Real.log B.q)) := by
    have t := (secant V h₁ h₂).mul_const (-Real.log B.q * width V)
    have inv : slope V * width V = 1 := mul_inv_cancel₀ (slope_pos V).ne'
    rw [mul_left_comm,inv,mul_one] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0,h₂] with n hn e
    have hh : -Real.log B.q * width V = n * B.ratio V n := by
      unfold ratio step
      have h : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hh,mul_left_comm,div_mul_cancel₀ _ e.ne']
  simpa only [add_sub_cancel,Real.exp_neg,Real.exp_log B.pos] using
    Real.tendsto_one_add_pow_exp_of_tendsto h

end Block
end Shannon.Parity
