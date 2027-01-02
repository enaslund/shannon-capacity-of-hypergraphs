module

public import Corners.Riesz.Steiner

/-!
# Moving the excess into the ball

A symmetrization parallel to w removes at least the volume of points
outside the target ball that land in its unoccupied part under translation
by w. The average of this overlap is controlled by the square of the excess.
-/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory Ball
open scoped ENNReal

variable {d n : ℕ} {R r : ℝ}

/-- The part of A outside D that could be moved inside by w. -/
def hit {X : Type} [Add X] (A D : Set X) (w : X) :=
  (A \ D) ∩ ((fun x => x+w) ⁻¹' (D \ A))

lemma hit_region {X : Type} [MeasureSpace X] [Add X] [MeasurableAdd X] {A D : Set X}
    (hA : Region A) (hD : MeasurableSet D) (w : X) : Region (hit A D w) :=
  (hA.diff hD).inter ((hD.diff hA.meas).preimage (measurable_add_const _))

lemma line_excess {A D : Set ℝ} (hA : Region A) (hD : Region D)
    (hd : ∀ s t : ℝ, |s| ≤ |t| → t ∈ D → s ∈ D) (w : ℝ) :
    volume (segment (volume.real A) \ D) + volume (hit A D w) ≤ volume (A \ D) := by
  let I := segment (volume.real A)
  rcases show I ⊆ D ∨ D ⊆ I from by
    by_cases h : I ⊆ D
    · exact Or.inl h
    right
    obtain ⟨s,hs,h'⟩ := not_subset.mp h
    intro t ht
    have e := lt_of_not_ge fun l => h' (hd s t l ht)
    obtain ⟨l,u⟩ := show -volume.real A/2 < s ∧ s ≤ volume.real A/2 from hs
    have k : |s| ≤ volume.real A/2 := abs_le.mpr ⟨by linarith,u⟩
    have j := abs_lt.mp (e.trans_le k)
    exact ⟨by linarith [j.1],j.2.le⟩
    with h|h
  · rw [sdiff_eq_empty.mpr h,measure_empty,zero_add]
    exact measure_mono inter_subset_left
  have fI := ((segment_region (volume.real A)).diff hD.meas).fin
  have fh := (hit_region hA hD.meas w).fin
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨fI,fh⟩) (hA.diff hD.meas).fin).mp
  rw [ENNReal.toReal_add fI fh]
  change volume.real (I \ D) + volume.real (hit A D w) ≤ volume.real (A \ D)
  rw [measureReal_sdiff h hD.meas (segment_region _).fin,length_segment measureReal_nonneg]
  have mp := measurePreserving_add_right (volume : Measure ℝ) w
  have u := (measureReal_mono (μ := volume) (show hit A D w ⊆ (fun x => x+w) ⁻¹' (D \ A) from
    inter_subset_right) ((hD.diff hA.meas).pre mp).fin).trans_eq
      (mp.measureReal_preimage (hD.meas.diff hA.meas).nullMeasurableSet)
  have k := measureReal_inter_add_sdiff (s := D) hA.meas hD.fin
  rw [inter_comm] at k
  linarith [measureReal_inter_add_sdiff (s := A) hD.meas hA.fin]

lemma Axis.excess {A : Set (Vec (n+1))} (a : Axis n)
    (hA : MeasurableSet A) (bA : A ⊆ disk _ R) (r : ℝ)
    {w : Vec (n+1)} (hw : a.f (rad w,0) = w) :
    volume.real (a.center A \ disk _ r) + volume.real (hit A (disk _ r) w) ≤
      volume.real (A \ disk _ r) := by
  have g := ball.sub hA bA
  have l := (hit_region g (disk_meas (R := r)) w)
  have h : volume (a.center A \ disk _ r) + volume (hit A (disk _ r) w) ≤
      volume (A \ disk _ r) := by
    rw [a.slices ((a.center_meas hA).diff disk_meas),a.slices l.meas,a.slices (hA.diff disk_meas),
      ← lintegral_add_left (show Measurable (fun z => volume (a.cut (a.center A \ disk _ r) z)) from
        measurable_measure_prodMk_right
        (((a.center_meas hA).diff disk_meas).preimage a.f.measurable))]
    apply lintegral_mono
    intro z
    have he : a.cut (hit A (disk _ r) w) z = hit (a.cut A z) (a.cut (disk _ r) z) (rad w) := by
      ext t
      have e : a.f (t + rad w, z) = a.f (t,z) + w := by
        simpa [hw] using a.add (t,z) (rad w,0)
      simp [cut,hit,e]
    dsimp only
    rw [he]
    change volume (a.cut (a.center A) z \ a.cut (disk _ r) z) + _ ≤ _
    rw [a.cut_center]
    refine line_excess (a.cut_region hA bA z) (a.cut_region disk_meas (Subset.refl _) z) ?_ _
    intro s t hst ht
    change rad (a.f (s,z)) ≤ r
    change rad (a.f (t,z)) ≤ r at ht
    apply le_trans _ ht
    nlinarith [a.sq (s,z),a.sq (t,z),rad_nn (a.f (t,z)),sq_abs s,sq_abs t,
      pow_le_pow_left₀ (abs_nonneg _) hst 2]
  have f := (g.diff (disk_meas (R := r))).fin
  have e := ENNReal.toReal_mono f h
  rw [ENNReal.toReal_add ((ENNReal.add_ne_top.mp (ne_of_lt (h.trans_lt f.lt_top))).1) l.fin] at e
  exact e

@[simp] lemma rad_neg (x : Vec d) : rad (-x) = rad x := by simp [rad]

lemma average {A D : Set (Vec d)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (bA : A ⊆ disk _ R) (bD : D ⊆ disk _ R) (e : volume.real A = volume.real D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, volume.real (hit A D w) ≤ c) :
    volume.real (A \ D)^2 ≤ c * vol d (2*R) := by
  have g := ball.sub hA bA
  have f := ball.sub hD bD
  have l := (g.diff hD).left (f.diff hA)
  have a : volume (left (A \ D) (D \ A)) ≤ ENNReal.ofReal c * volume (disk d (2*R)) := by
    rw [← setLIntegral_const,← lintegral_indicator disk_meas,Measure.volume_eq_prod,
      Measure.prod_apply_symm l.meas]
    apply lintegral_mono
    intro w
    change volume (hit A D w) ≤ _
    by_cases hw : w ∈ disk d (2*R)
    · rw [indicator_of_mem hw]
      exact (ENNReal.le_ofReal_iff_toReal_le (hit_region g hD w).fin hc).mpr (h w)
    · have q : hit A D w = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨hx,hy⟩
        have hx' : rad x ≤ R := bA hx.1
        have hy' : rad (x+w) ≤ R := bD hy.1
        have u := rad_add (x+w) (-x)
        rw [show x+w+ -x = w by abel,rad_neg] at u
        exact hw (show rad w ≤ 2*R by linarith)
      rw [q,measure_empty]; exact bot_le
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top disk_fin) a
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at b
  have eq : volume.real (D \ A) = volume.real (A \ D) := by
    have k := measureReal_inter_add_sdiff (s := D) hA f.fin
    rw [inter_comm] at k
    linarith [measureReal_inter_add_sdiff (s := A) hD g.fin]
  change volume.real (left (A \ D) (D \ A)) ≤ _ at b
  rw [mass_left (g.diff hD) (f.diff hA),eq,← sq] at b
  exact b

end Corners.Riesz
