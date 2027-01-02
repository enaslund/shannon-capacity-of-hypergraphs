module

public import Corners.Gaussian.Overlap

/-!
# A binary test for two lifts

Randomize a statistic s in [-1,1] to a sign of mean s. Using the two
likelihood ratios for that sign gives a trial weight with an affine
minorant for its logarithm. Only scalar calculus is needed.
-/

@[expose] public section
noncomputable section
namespace Corners.Gauss.Test
open Real Set

def divg (b c : ℝ) :=
  (1+b)/2*(log (1+b)-log (1+c)) + (1-b)/2*(log (1-b)-log (1-c))

def slope (b c : ℝ) :=
  ((log (1+b)-log (1+c)) - (log (1-b)-log (1-c)))/2

def weight (b c s : ℝ) :=
  (1+s)/2*((1+b)/(1+c)) + (1-s)/2*((1-b)/(1-c))

variable {b c s : ℝ}

lemma divergence (hb : b < 1) (hc : c ∈ Icc (-b) b) : (b-c)^2/2 ≤ divg b c := by
  let F := fun y => divg b y - (b-y)^2/2
  have der (y : ℝ) (hy : y ∈ Icc (-b) b) :
      HasDerivAt F ((y-b)*y^2/((1+y)*(1-y))) y := by
    have hp : 0 < 1+y := by linarith [hy.1]
    have hm : 0 < 1-y := by linarith [hy.2]
    have h := hasDerivAt_id' y
    have h₁ := (((h.const_add 1).log hp.ne').const_sub (log (1+b))).const_mul ((1+b)/2)
    have h₂ := (((h.const_sub 1).log hm.ne').const_sub (log (1-b))).const_mul ((1-b)/2)
    convert! (h₁.add h₂).sub (((h.const_sub b).pow 2).div_const 2) using 1
    field_simp
    ring
  have ha : AntitoneOn F (Icc (-b) b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy => (der y hy).continuousAt.continuousWithinAt)
      (fun y hy => (der y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨hl,hr⟩ := interior_subset hy
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (by linarith))
  have h := ha hc (right_mem_Icc.mpr (hc.1.trans hc.2)) hc.2
  change F b ≤ _ at h
  rw [show F b = 0 by simp [F,divg]] at h
  exact sub_nonneg.mp h

lemma slope_bounds (hb : b < 1) (hc : c ∈ Icc (-b) b) :
    |slope b c| ≤ log (1+b)-log (1-b) := by
  have h₁ := log_le_log (show 0 < 1-b by linarith) (show 1-b ≤ 1+c by linarith [hc.1])
  have h₂ := log_le_log (show 0 < 1-b by linarith) (show 1-b ≤ 1-c by linarith [hc.2])
  have h₃ := log_le_log (show 0 < 1+c by linarith [hc.1]) (show 1+c ≤ 1+b by linarith [hc.2])
  have h₄ := log_le_log (show 0 < 1-c by linarith [hc.2]) (show 1-c ≤ 1+b by linarith [hc.1])
  unfold slope
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma lower (hb : b < 1) (hc : c ∈ Icc (-b) b) (hs : |s| ≤ 1) :
    exp ((b-c)^2/2 + slope b c * (s-b)) ≤ weight b c s := by
  have h₁ : 0 < 1+b := by linarith [hc.1,hc.2]
  have h₂ : 0 < 1-b := by linarith
  have h₃ : 0 < 1+c := by linarith [hc.1]
  have h₄ : 0 < 1-c := by linarith [hc.2]
  apply le_trans (exp_le_exp.mpr (add_le_add_left (divergence hb hc) (slope b c * (s-b))))
  have h := convexOn_exp.2 (mem_univ (log (1+b)-log (1+c))) (mem_univ (log (1-b)-log (1-c)))
    (show 0 ≤ (1+s)/2 by linarith [(abs_le.mp hs).1]) (show 0 ≤ (1-s)/2 by linarith [(abs_le.mp hs).2])
    (by ring)
  simp only [smul_eq_mul,exp_sub,exp_log h₁,exp_log h₂,exp_log h₃,exp_log h₄] at h
  apply le_trans _ h
  apply exp_le_exp.mpr
  unfold divg slope
  exact le_of_eq (by ring)

lemma upper (hb : b < 1) (hc : c ∈ Icc (-b) b) (hs : |s| ≤ 1) :
    weight b c s ≤ 2/(1-b) := by
  have h : 0 < 1-b := by linarith
  have h₁ : (1+b)/(1+c) ≤ 2/(1-b) :=
    by gcongr <;> linarith [hc.1,hc.2]
  have h₂ : (1-b)/(1-c) ≤ 2/(1-b) :=
    by gcongr <;> linarith [hc.1,hc.2]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by linarith [(abs_le.mp hs).1] : 0 ≤ (1+s)/2)) (mul_le_mul_of_nonneg_left h₂
    (by linarith [(abs_le.mp hs).2] : 0 ≤ (1-s)/2))).trans_eq (by ring)

lemma balance {x y u : ℝ} (hb : b < 1) (hc : c ∈ Icc (-b) b)
    (e : c = b*(1-u)) (h : x*u = y*(2-u)) (s : ℝ) :
    x * weight b c s + y * weight b (-c) (-s) = x+y := by
  have h₁ : 0 < 1+c := by linarith [hc.1]
  have h₂ : 0 < 1-c := by linarith [hc.2]
  have h₃ : x*(1+b) + y*(1-b) = (x+y)*(1+c) := by rw [e]; linarith [congrArg (b * ·) h]
  have h₄ : x*(1-b) + y*(1+b) = (x+y)*(1-c) := by rw [e]; linarith [congrArg (b * ·) h]
  unfold weight
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  calc
    _ = (1+s)/2 * ((x*(1+b)+y*(1-b))/(1+c)) +
        (1-s)/2 * ((x*(1-b)+y*(1+b))/(1-c)) := by ring
    _ = _ := by rw [h₃,h₄,mul_div_cancel_right₀ _ h₁.ne',mul_div_cancel_right₀ _ h₂.ne']; ring

end Corners.Gauss.Test
