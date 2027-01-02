module

public import Corners.Trial.Plane

/-!
# Averaging the translated mesh

Integration over one fundamental square accounts for jumps in the weights.
Only the one-dimensional estimate of the normalizing constant needs to be uniform.
-/

public section
noncomputable section
namespace Corners.Trial
open MeasureTheory Set Real Coding Filter Topology
open scoped ENNReal

variable {m p : ℕ}

lemma mesh_average (hm : 0 < m) {F : ℝ × ℝ → ℝ} (hf : AEMeasurable F) (hn : ∀ x, 0 ≤ F x)
    {b : ℝ} (h : ∀ a, ∀ s : Finset (ℤ × ℤ), ∑ z ∈ s, F (sampleAt m a z) ≤ b) :
    (∫ x, F x) ≤ b / (m:ℝ)^2 := by
  let B := Ico (0:ℝ) (1/m) ×ˢ Ico (0:ℝ) (1/m)
  let t (z : ℤ × ℤ) (x : ℝ × ℝ) := sampleAt m x z
  let U (z : ℤ × ℤ) := (fun x : ℝ × ℝ => (x.1-z.1/(m:ℝ),x.2-z.2/(m:ℝ))) ⁻¹' B
  have ht (z) : MeasurePreserving (t z) :=
    (measurePreserving_add_right volume (z.1/(m:ℝ))).prod
      (measurePreserving_add_right volume (z.2/(m:ℝ)))
  have e (z) : t z ⁻¹' U z = B := by ext x; simp [t,U,sampleAt,point]
  have cov : univ = ⋃ z, U z := by
    have c (x : ℝ) : x - ⌊x*m⌋/(m:ℝ) ∈ Ico (0:ℝ) (1/m) := by
      constructor
      · rw [sub_nonneg,div_le_iff₀ (by positivity)]
        exact Int.floor_le _
      · rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ (by positivity)]
        linarith [Int.lt_floor_add_one (x*m)]
    symm
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨(⌊x.1*(m:ℝ)⌋,⌊x.2*(m:ℝ)⌋),c x.1,c x.2⟩
  have hb : 0 ≤ b := by simpa using h 0 ∅
  let g x := ENNReal.ofReal (F x)
  have hg : AEMeasurable g := hf.ennreal_ofReal
  have eq (z) : (∫⁻ x in U z, g x) = ∫⁻ x in B, g (t z x) := by
    have he : MeasurableEmbedding (t z) :=
      (MeasurableEquiv.addRight (z.1/(m:ℝ),z.2/(m:ℝ))).measurableEmbedding
    rw [← (ht z).setLIntegral_comp_preimage_emb he g (U z),e]
  have H : (∫⁻ x, g x) ≤ ENNReal.ofReal (b/(m:ℝ)^2) := by
    apply le_trans _ (show (∫⁻ _x in B, ENNReal.ofReal b) ≤ _ by
      apply le_of_eq
      rw [setLIntegral_const,Measure.volume_eq_prod]
      unfold B
      rw [Measure.prod_prod,Real.volume_Ico,sub_zero,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hb]
      congr 1; ring)
    rw [← setLIntegral_univ,cov]
    apply (lintegral_iUnion_le _ _).trans
    simp_rw [eq]
    rw [← lintegral_tsum (f := fun i x => g (t i x)) (fun z => (hg.comp_quasiMeasurePreserving (ht z).quasiMeasurePreserving).restrict)]
    apply lintegral_mono
    intro a
    dsimp only
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => (ENNReal.ofReal_sum_of_nonneg (s := s)
      (fun z _ => hn (sampleAt m a z))).symm.le.trans (ENNReal.ofReal_le_ofReal (h a s))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- The continuous trial weight principle. -/
theorem integral_bound {f : ℝ → ℝ} {r : ℝ → ℝ → ℝ} (hp : 0 < p)
    (hf : Bell f) (hr : Rule p f r) (hd : AEMeasurable (density f r)) :
    (∫ z, density f r z) ≤ ratio p := by
  have : NeZero p := ⟨hp.ne'⟩
  have ht := theta_pos p
  rw [ratio,le_div_iff₀ (by positivity)]
  by_contra! he
  obtain ⟨b,hb,hg⟩ := exists_between he
  have hb' := ht.trans hb
  have e : Tendsto (fun m : ℕ => b * (1/(p:ℝ) + 2*f 0/(m:ℝ))^2)
      atTop (𝓝 (b/(p:ℝ)^2)) := by
    simpa [one_div,div_eq_mul_inv] using
      (((tendsto_const_nhds (x := 1/(p:ℝ))).add
        (tendsto_const_nhds (x := 2*f 0) |>.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))).pow 2).const_mul b
  rw [← div_lt_iff₀ (by positivity)] at hg
  apply hb.not_ge
  apply of_trials
  filter_upwards [eventually_gt_atTop p,e.eventually (gt_mem_nhds hg)] with m hm hu hmp
  have hpm : p.Coprime m := (hmp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hm)).symm
  have hm := hp.trans hm
  have : NeZero m := ⟨hm.ne'⟩
  by_contra! h
  change b * (1/(p:ℝ) + 2*f 0/m)^2 < _ at hu
  rw [show b * (1/(p:ℝ) + 2*f 0/m)^2 = b * ((m:ℝ)/p+2*f 0)^2 / (m:ℝ)^2 by
    field_simp] at hu
  apply hu.not_ge
  apply mesh_average hm hd (hr.nonneg hf)
  intro a s
  obtain ⟨t,he⟩ := finite_trial (m := m) hp hpm hf hr a s
  have H := h t
  have hf₀ := hf.pos 0
  rw [he, div_lt_iff₀ (by positivity)] at H
  exact H.le

end Corners.Trial
