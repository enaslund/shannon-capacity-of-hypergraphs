module

public import Corners.Ball.Cap
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Two-sided estimates for the ball probability -/

public section
noncomputable section
namespace Corners.Ball
open Real Riesz MeasureTheory Set

variable {d n : ℕ}

lemma vol_reverse (hn : 0 < n) :
    vol n 1 ≤ √(↑(n+1) : ℝ) * vol (n+1) 1 := by
  let a := (n:ℝ)/2+1
  have ha : 0 < a := by unfold a; positivity
  have h := gamma_half ha
  rw [Gamma_add_one ha.ne'] at h
  have q : Gamma (↑(n+1)/2+1) ≤ √a * Gamma a := by
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos ha)
    rw [← mul_assoc,mul_self_sqrt ha.le,show (↑(n+1):ℝ)/2+1 = a+1/2 by unfold a; push_cast; ring]
    exact h
  have h1 := Gamma_pos_of_pos ha
  have h2 := Gamma_pos_of_pos (show (0:ℝ) < ↑(n+1)/2+1 by positivity)
  have t : √a ≤ √(↑(n+1):ℝ) * √π := by
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    unfold a
    push_cast
    nlinarith [pi_gt_three,Nat.cast_nonneg (α := ℝ) n]
  rw [vol_eq hn zero_le_one,vol_eq (Nat.succ_pos n) zero_le_one,one_pow,one_pow,
    one_mul,one_mul,pow_succ]
  have hh := q.trans (mul_le_mul_of_nonneg_right t h1.le)
  unfold a at h1 hh
  field_simp
  convert! hh using 1 <;> push_cast <;> ring_nf

lemma ratio_bounds (hd : 2 ≤ d) :
    beta^d / (4 * √(d:ℝ)) ≤ ballRatio d ∧ ballRatio d ≤ 6 * beta^d / √(d:ℝ) := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have b := beta_pos
    have hh := vol_pos hn (show (0:ℝ) < 1 by norm_num)
    have hk := vol_pos (Nat.succ_pos n) (show (0:ℝ) < 1 by norm_num)
    have hp : 0 < (↑(n+1):ℝ) := by positivity
    have l : √(↑(n+1):ℝ) * vol (n+1) 1 ≤ 4 * vol n 1 := by
      simpa using vol_step hn (show (0:ℝ) < 1 by norm_num)
    have p : √(↑(n+1):ℝ)/4 ≤ vol n 1 / vol (n+1) 1 :=
      (le_div_iff₀ hk).mpr (by linarith)
    have q : vol n 1 / vol (n+1) 1 ≤ √(↑(n+1):ℝ) := (div_le_iff₀ hk).mpr (vol_reverse hn)
    have hs : (2:ℝ)/3 ≤ beta := by nlinarith [beta_sq]
    rw [formula,mul_div_assoc]
    have hu : (1:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_pos _
    obtain ⟨i,j⟩ := area_bounds n
    constructor
    · refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 3)) i
        (by positivity) (by positivity))
      rw [pow_succ beta (n+1)]
      field_simp
      rw [sq_sqrt hp.le]
      push_cast
      nlinarith
    · refine (mul_le_mul (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 3)) j
        (by exact le_trans (by positivity) i) (by positivity)).trans ?_
      rw [pow_succ beta (n+1)]
      field_simp
      rw [sq_sqrt hp.le]
      push_cast
      nlinarith [beta_le_one]

lemma one_ratio : ballRatio 1 = 3/4 := by
  have e : vol 1 1 = 2 := by
    have h : (coords 0).symm ⁻¹' disk 1 1 = Icc (-1:ℝ) 1 ×ˢ univ := by
      ext ⟨t,z⟩
      have a := rad_pair t z
      rw [Subsingleton.elim z 0,rad_zero] at a
      change rad ((coords 0).symm (t,z)) ≤ 1 ↔ _
      rw [Subsingleton.elim z 0,mem_prod,mem_Icc, and_iff_left (mem_univ _)]
      constructor
      · intro h; constructor <;> nlinarith [rad_nn ((coords 0).symm (t,0))]
      · rintro ⟨l,k⟩; nlinarith
    rw [vol,← ((coords_vol 0).symm _).measureReal_preimage disk_meas.nullMeasurableSet,h,
      mass_prod,volume_real_Icc,measureReal_def,MeasureTheory.Measure.volume_pi_eq_dirac 0,
      MeasureTheory.measure_univ]
    norm_num
  rw [formula 0,vol_empty zero_le_one,e]
  norm_num [sectionArea]

end Corners.Ball
