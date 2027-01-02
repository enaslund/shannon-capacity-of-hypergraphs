module

public import Corners.Lattice.Collision
public import Corners.Ball.Triangles

/-!
# Averaging over the shear

Attach an interval of length D to each slice. These cylinders are disjoint,
and their union is contained in the ball enlarged by D.
-/

@[expose] public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory Set Ball Real
open scoped ENNReal

variable {n d : ℕ} {R D : ℝ}

def slabAt (n : ℕ) (R D t a : ℝ) (k : Levels a) :=
  Ico (t + k.val*D) (t + k.val*D + D) ×ˢ slice n R (t + k.val*D)

lemma slab_disjoint (hD : 0 < D) (n : ℕ) (R t a : ℝ) :
    Pairwise (Function.onFun Disjoint (slabAt n R D t a)) := by
  have h (i j : Levels a) (hij : i.val < j.val) :
      Disjoint (slabAt n R D t a i) (slabAt n R D t a j) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨_,hi⟩,_⟩ ⟨⟨hj,_⟩,_⟩
    have e : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Int.add_one_le_of_lt hij
    linarith [mul_le_mul_of_nonneg_right e hD.le]
  intro i j hij
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Subtype.ext he)) with a|a
  · exact h i j a
  · exact (h j i a).symm

lemma slab_ball (hR : 0 < R) (t a : ℝ) :
    (⋃ k, slabAt n R D t a k) ⊆ (coords n).symm ⁻¹' disk (n+1) (R+D) := by
  rintro ⟨s,x⟩ h
  obtain ⟨k,⟨hl,hu⟩,hx⟩ := mem_iUnion.mp h
  let b := t + k.val*D
  change b ≤ s at hl
  change s < b+D at hu
  change rad ((coords n).symm (b,x)) ≤ R at hx
  have e : rad ((coords n).symm (b,x))^2 ≤ R^2 := pow_le_pow_left₀ (rad_nn _) hx 2
  rw [rad_pair] at e
  have hb : b ≤ R := by nlinarith [sq_nonneg (rad x)]
  change rad ((coords n).symm (s,x)) ≤ R+D
  apply le_of_sq_le_sq _ (by linarith)
  rw [rad_pair]
  nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_right (show s-b ≤ D by linarith) hR.le,
    pow_le_pow_left₀ (sub_nonneg.mpr hl) (show s-b ≤ D by linarith) 2]

theorem failure {M : ℕ} (hD : 0 < D) (hR : 0 < R) (hr : 2*R < 1)
    (hM : 0 < M) (x : Vec (n+1)) {g : Torus (n+1)} (hg : M • g = 0) :
    D * volume.real (bad R D M x g) ≤ vol (n+1) (R+D) := by
  let t := base x D g
  let a := rep (g 0)
  have m (k) : MeasurableSet (slabAt n R D t a k) := measurableSet_Ico.prod slice_meas
  have h : ENNReal.ofReal D * volume (bad R D M x g) ≤
      volume (disk (n+1) (R+D)) := by
    apply le_trans _ (le_of_eq (((coords_vol n).symm _).measure_preimage
      disk_meas.nullMeasurableSet))
    apply le_trans _ (measure_mono (slab_ball hR t a))
    apply (mul_le_mul_right (measure_iUnion_le (hit R D M x g)) _).trans
    rw [measure_iUnion (slab_disjoint hD n R t a) m, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [hit_vol hr hM hg,slabAt,Measure.volume_eq_prod,Measure.prod_prod,volume_Ico,add_sub_cancel_left]
  have H := ENNReal.toReal_mono disk_fin h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le] at H
  exact H

/-- Choose the vertical mesh D small relative to both radii R and R/P. -/
lemma parameters {P M : ℝ} (hd : 2 ≤ d) (hp : 1 ≤ P) (he : P^d = M) :
    ∃ R : ℝ, 0 < R ∧ 2*R < 1 ∧ M*R < 1 ∧
      let D := 8*vol d R
      vol d (R+D) ≤ 2*D/15 ∧ M*vol d (R/P+D) ≤ 2*D/15 := by
  have hd' : 0 < d := by omega
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hp' : 0 < P := by linarith
  have hm : 1 ≤ M := he ▸ one_le_pow₀ hp
  have hm' : 0 < M := by linarith
  let a := 1/(16*(d:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have eq : (d:ℝ)*a = 1/16 := by unfold a; field_simp
  have ha' : a ≤ 1/16 := by rw [← eq]; exact le_mul_of_one_le_left ha.le h₀
  have ho := vol_pos hd' (show (0:ℝ) < 1 by norm_num)
  let R := min (1/(4*M)) (a/(8*P*vol d 1))
  have hr : 0 < R := by unfold R; positivity
  have hu := (le_div_iff₀ (show 0 < 4*M by positivity)).mp
    (show R ≤ 1/(4*M) from min_le_left _ _)
  have h' : R ≤ 1/4 := by nlinarith
  refine ⟨R,hr,by linarith,by linarith,?_⟩
  let D := 8 * vol d R
  have h₁ : D ≤ a * (R/P) := by
    have h : R * (8*P*vol d 1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    unfold D
    rw [scale_unit d hr.le,← mul_div_assoc,le_div_iff₀ hp']
    have k := pow_le_pow_of_le_one hr.le (show R ≤ 1 by linarith) hd
    nlinarith only [mul_le_mul_of_nonneg_right h hr.le,
      mul_le_mul_of_nonneg_left k (show 0 ≤ 8*P*vol d 1 by positivity)]
  have h₂ : (1+a)^d ≤ 16/15 := by
    have k := one_add_mul_le_pow (show -2 ≤ -a by linarith) d
    have l : 15/16 ≤ (1-a)^d := by rw [sub_eq_add_neg]; linarith
    have h := mul_le_mul_of_nonneg_left l (pow_nonneg (by positivity : 0 ≤ 1+a) d)
    rw [← mul_pow] at h
    have m : 0 ≤ (1+a)*(1-a) := mul_nonneg (by positivity) (by linarith)
    linarith [h.trans (pow_le_one₀ m (by nlinarith))]
  have k (t : ℝ) (ht : 0 < t) (u : R/P ≤ t) : vol d (t+D) ≤ 16/15 * vol d t := by
    have e : vol d (t+D) ≤ vol d ((1+a)*t) :=
      measureReal_mono (Riesz.disk_mono _ (by nlinarith)) disk_fin
    rw [vol_scale hd' ht.le (by positivity : 0 ≤ 1+a)] at e
    exact e.trans (mul_le_mul_of_nonneg_right h₂ (vol_pos hd' ht).le)
  constructor
  · linarith only [k R hr (div_le_self hr.le hp)]
  · have e : M * vol d (R/P) = vol d R := by
      rw [← he,← vol_scale hd' (by positivity) hp'.le,mul_div_cancel₀ R hp'.ne']
    have z := mul_le_mul_of_nonneg_left (k (R/P) (by positivity) le_rfl) hm'.le
    linarith only [z,e]

end Corners.Lattice
