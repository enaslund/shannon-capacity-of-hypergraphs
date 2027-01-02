module

public import Corners.Riesz.Balance
public import Corners.Mix

/-! # Sharp comparison with the ball, including sets of unbounded support -/

public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory Ball Filter Topology

variable {d : ℕ} {r s t R : ℝ} {A B C : Set (Vec d)}

lemma radius (hd : 0 < d) {a : ℝ} (ha : 0 < a) : ∃ r : ℝ, 0 < r ∧ a = vol d r := by
  have h := vol_pos hd (show (0:ℝ) < 1 by norm_num)
  let r := (a / vol d 1) ^ ((d:ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  have e := vol_scale hd (show (0:ℝ) ≤ 1 by norm_num) hr.le
  rw [mul_one,show r^d = a / vol d 1 from Real.rpow_inv_natCast_pow (by positivity) hd.ne',
    div_mul_cancel₀ _ h.ne'] at e
  exact e.symm

lemma balanced_mass (hd : 0 < d) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    J d r s t ≤ ballRatio d * mix (vol d r) (vol d s) (vol d t) := by
  let p := (r*s*t)^((↑(3:ℕ):ℝ)⁻¹)
  have hp : 0 < p := by unfold p; positivity
  have e : r*s*t = p^3 := (Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0)).symm
  have m : mix (vol d r) (vol d s) (vol d t) = vol d p ^ 2 := by
    apply (pow_left_inj₀ (mix_nonneg (vol_pos hd hr).le (vol_pos hd hs).le (vol_pos hd ht).le)
      (sq_nonneg _) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [mix_cube (vol_pos hd hr).le (vol_pos hd hs).le (vol_pos hd ht).le,
      vol_eq hd hr.le,vol_eq hd hs.le,vol_eq hd ht.le,vol_eq hd hp.le]
    generalize Real.sqrt _ ^ d / _ = a
    rw [show r^d*a*(s^d*a)*(t^d*a) = (r*s*t)^d*a^3 by ring,e,
      show (p^3)^d = (p^d)^3 by ring]
    ring
  apply (balanced d hr hs ht hp e).trans
  have v := vol_pos hd (show (0:ℝ) < 1 by norm_num)
  have f := vol_scale hd (show (0:ℝ) ≤ 1 by norm_num) hp.le
  rw [mul_one] at f
  rw [m,f,J_scale d hp,ratio_eq]
  exact le_of_eq (by field_simp)

lemma disk_mono (d : ℕ) {u v : ℝ} (h : u ≤ v) : disk d u ⊆ disk d v :=
  fun _ hx => le_trans hx h

lemma sharp_bounded (hd : 0 < d)
    (ha : Region A) (hb : Region B) (hc : Region C)
    (bA : A ⊆ disk _ R) (bB : B ⊆ disk _ R) (bC : C ⊆ disk _ R) :
    volume.real (sumsIn A B C) ≤ ballRatio d * mix (volume.real A) (volume.real B) (volume.real C) := by
  by_cases h : 0 < volume.real (sumsIn A B C)
  · have ab := h.trans_le ((measureReal_mono (show sumsIn A B C ⊆ A ×ˢ B from
      fun _ u => ⟨u.1,u.2.1⟩) (ha.prod hb).fin).trans_eq (mass_prod _ _))
    have ac := h.trans_le ((measureReal_mono (show sumsIn A B C ⊆ left A C from
      fun _ u => ⟨u.1,u.2.2⟩) (ha.left hc).fin).trans_eq (mass_left ha hc))
    obtain ⟨r,hr,er⟩ := radius hd (pos_of_mul_pos_left ab measureReal_nonneg)
    obtain ⟨s,hs,es⟩ := radius hd (pos_of_mul_pos_right ab measureReal_nonneg)
    obtain ⟨t,ht,et⟩ := radius hd (pos_of_mul_pos_right ac measureReal_nonneg)
    rw [er,es,et]
    cases d with
    | zero => omega
    | succ n =>
      let u := max R (max r (max s t))
      have hR : R ≤ u := le_max_left _ _
      have h' : max r (max s t) ≤ u := le_max_right _ _
      obtain ⟨a,b,c⟩ := (show r ≤ u ∧ s ≤ u ∧ t ≤ u by simpa [max_le_iff] using h')
      exact (rearrange (hr.le.trans a)
        ⟨ha.meas,bA.trans (disk_mono _ hR),disk_mono _ a,er⟩
        ⟨hb.meas,bB.trans (disk_mono _ hR),disk_mono _ b,es⟩
        ⟨hc.meas,bC.trans (disk_mono _ hR),disk_mono _ c,et⟩).trans (balanced_mass hd hr hs ht)
  · exact (le_of_not_gt h).trans (mul_nonneg (ratio_nn d)
      (mix_nonneg measureReal_nonneg measureReal_nonneg measureReal_nonneg))

theorem sharp (hd : 0 < d) (ha : Region A) (hb : Region B) (hc : Region C) :
    volume.real (sumsIn A B C) ≤ ballRatio d * mix (volume.real A) (volume.real B) (volume.real C) := by
  let D (n : ℕ) := disk d n
  let E (n : ℕ) := sumsIn (A ∩ D n) (B ∩ D n) (C ∩ D n)
  have m : Monotone E := by
    intro i j h
    have f : D i ⊆ D j := disk_mono _ (by exact_mod_cast h)
    exact fun _ e => ⟨⟨e.1.1,f e.1.2⟩,⟨e.2.1.1,f e.2.1.2⟩,e.2.2.1,f e.2.2.2⟩
  have e : ⋃ n, E n = sumsIn A B C := by
    ext ⟨x,y⟩
    rw [mem_iUnion]
    constructor
    · rintro ⟨_,h⟩; exact ⟨h.1.1,h.2.1.1,h.2.2.1⟩
    · rintro ⟨a,b,c⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (max (rad x) (max (rad y) (rad (x+y))))
      obtain ⟨l,u,v⟩ := (show rad x ≤ n ∧ rad y ≤ n ∧ rad (x+y) ≤ n by
        simpa [max_le_iff] using hn.le)
      exact ⟨n,⟨a,l⟩,⟨b,u⟩,c,v⟩
  have h := tendsto_measure_iUnion_atTop (μ := volume) m
  rw [e] at h
  apply le_of_tendsto ((ENNReal.tendsto_toReal (ha.tri hb hc.meas).fin).comp h)
  refine Eventually.of_forall fun n => ?_
  apply (sharp_bounded hd (ha.inter (disk_meas (R := (n:ℝ)))) (hb.inter disk_meas)
    (hc.inter disk_meas) inter_subset_right inter_subset_right inter_subset_right).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul (mul_le_mul (measureReal_mono inter_subset_left ha.fin)
      (measureReal_mono inter_subset_left hb.fin) measureReal_nonneg measureReal_nonneg)
      (measureReal_mono inter_subset_left hc.fin) measureReal_nonneg
      (mul_nonneg measureReal_nonneg measureReal_nonneg)) (by norm_num)) (ratio_nn d)

end Corners.Riesz
