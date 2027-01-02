module

public import Corners.Beta
public import Corners.Sheets
public import Corners.Ball.Product
import Mathlib.Tactic.Ring

/-!
# The sum-lifting upper bound

The torsion index keeps all sheets of the three lifts separate. On each
sheet we use the ball comparison, then sum by the arithmetic-geometric
mean inequality.
-/

public section
noncomputable section
namespace Corners
open MeasureTheory Set

variable {d q : ℕ} {S : Block d}

lemma finite_mix {G : Type} [AddCommGroup G] [Fintype G] {x y z : G → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (sz : ∑ i, z i = 1) :
    ∑ i, ∑ j, mix (x i) (y j) (z (i+j)) ≤ 1 := by
  have t (i) (f : G → ℝ) (s : ∑ i, f i = 1) :
      ∑ j, x i * f (i+j) = x i := by
    rw [← Finset.mul_sum,show ∑ j, f (i+j) = 1 from (Equiv.sum_comp (Equiv.addLeft i) f).trans s,mul_one]
  have a : ∑ i, ∑ j, x i * y j = 1 := by simp_rw [← Finset.mul_sum,sy,mul_one,sx]
  have b : ∑ i, ∑ j, x i * z (i+j) = 1 := by simp_rw [t _ _ sz,sx]
  have c : ∑ i, ∑ j, y j * z (i+j) = 1 := by
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,j]
      rw [← Finset.mul_sum,show ∑ i, z (i+j) = 1 from (Equiv.sum_comp (Equiv.addRight j) z).trans sz,mul_one]
    exact sy
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => mix_bound (hx i) (hy j) (hz (i+j))
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  linarith only [a,b,c,h]

theorem upper_on_set (hd : 0 < d) (hS : MeasurableSet S) (hs : Sums S) : volume.real S ≤ ballRatio d := by
  obtain ⟨q,a,b,c,hq,ha,hb,hc,he⟩ := hs
  have : NeZero q := ⟨hq.ne'⟩
  let F (ij : labels d q × labels d q) := S ∩ (part a ij.1 ×ˢ part b ij.2)
  have cov : S ⊆ ⋃ ij, F ij := fun z hz =>
    mem_iUnion.mpr ⟨(index ha z.1,index hb z.2),hz,index_mem ha z.1,index_mem hb z.2⟩
  apply (measureReal_mono cov).trans
  apply (measureReal_iUnion_fintype_le F).trans
  rw [Fintype.sum_prod_type]
  have h := finite_mix (x := fun i : labels d q => volume.real (sheet a i))
    (y := fun i => volume.real (sheet b i)) (z := fun i => volume.real (sheet c i))
    (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    ha.sheet_total hb.sheet_total hc.sheet_total
  apply le_trans _ ((mul_le_mul_of_nonneg_left h (Riesz.ratio_nn d)).trans (mul_one _).le)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let A := sheet a i
  let B := sheet b j
  let C := sheet c (i+j)
  have hv : volume (F (i,j)) =
      volume ((fun z : Vec d × Vec d => (project d z.1 + i,project d z.2 + j)) ⁻¹' S ∩
        (A ×ˢ B)) :=
    chart_prod (d := d) (i := i.val) (j := j.val) (ha.sheet_meas i) (hb.sheet_meas j)
      (inj_sheet _ _) (inj_sheet _ _) hS
  have hA : Riesz.Region A := ⟨ha.sheet_meas i,ha.sheet_finite i⟩
  have hB : Riesz.Region B := ⟨hb.sheet_meas j,hb.sheet_finite j⟩
  have hC : Riesz.Region C := ⟨hc.sheet_meas (i+j),hc.sheet_finite (i+j)⟩
  refine le_trans ?_ (Riesz.sharp hd hA hB hC)
  rw [measureReal_def,hv]
  apply ENNReal.toReal_mono (hA.tri hB hC.meas).fin
  apply measure_mono
  rintro ⟨u,v⟩ ⟨h,hu,hv⟩
  exact ⟨hu,hv,sum_on_sheet he hu hv h⟩

theorem ball_upper (hd : 0 < d) : v d ≤ ballRatio d :=
  (best_spec (empty_common d).sums).mpr fun _ => upper_on_set hd

theorem v_upper (d : ℕ) : v d ≤ beta^d := by
  rcases d.eq_zero_or_pos with rfl|hd
  · rw [pow_zero]; exact (v_bounds 0).2
  · exact (ball_upper hd).trans (Ball.bound hd)

theorem sum_upper : cSum ≤ beta := by
  unfold cSum
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  apply le_of_pow_le_pow_left₀ hd.ne' beta_pos.le
  rw [Real.rpow_inv_natCast_pow (v_bounds d).1 hd.ne']
  exact v_upper d

end Corners
