module

public import Corners.Trim

/-!
# Sampling a measurable set on two affine orbits with a common direction

The samples at distinct pairs need not be independent. Center first in the
second variable, use orthogonality within rows, then apply the same argument
in the opposite direction to the row means.
-/

@[expose] public section
noncomputable section
namespace Corners.Orbit
open MeasureTheory Finset

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

lemma sum_square (I : Finset ℤ) (f : ℤ → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i ω, |f i ω| ≤ 1)
    (he : ∀ i j, i ≠ j → ∫ ω, f i ω * f j ω = 0) :
    Integrable (fun ω => (∑ i ∈ I, f i ω)^2) ∧
      (∫ ω, (∑ i ∈ I, f i ω)^2) ≤ I.card := by
  have ht (i j : ℤ) (ω : Ω) : ‖f i ω * f j ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb j ω)).trans (hb i ω)
  have hi (i j : ℤ) : Integrable (fun ω => f i ω * f j ω) :=
    Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable 1
      (ae_of_all _ (ht i j))
  have h (i : ℤ) (_ : i ∈ I) := integrable_finsetSum I (fun j _ => hi i j)
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h]
  suffices ∀ i ∈ I, (∫ ω, ∑ j ∈ I, f i ω * f j ω) ≤ 1 by
    simpa using sum_le_sum this
  intro i hi'
  rw [integral_finsetSum _ (fun j _ => hi i j),sum_eq_single_of_mem i hi'
    (fun j _ hji => he i j hji.symm)]
  simpa using integral_mono (hi i i) (integrable_const (1:ℝ))
    (fun ω => (le_abs_self _).trans (ht i i ω))

variable {T : Type} [MeasureSpace T] [IsProbabilityMeasure (volume : Measure T)]
    {x y : ℤ → Ω → T}

def Joint (x y : ℤ → Ω → T) :=
  ∀ r s t, s ≠ t → MeasurePreserving (fun ω => (x r ω,y s ω,y t ω))

lemma centered (I : Finset ℤ) (h : Joint x y)
    (f : T × T → ℝ) (hm : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (he : ∀ u, ∫ v, f (u,v) = 0) :
    ∃ G : Ω → ℝ, Integrable G ∧ (∫ ω, G ω) ≤ (I.card:ℝ)^3 ∧
      ∀ ω, (∑ r ∈ I, ∑ s ∈ I, f (x r ω,y s ω))^2 ≤ G ω := by
  let F (r s : ℤ) (ω : Ω) := f (x r ω,y s ω)
  have hv (r s t : ℤ) (hst : s ≠ t) : (∫ ω, F r s ω * F r t ω) = 0 := by
    let g (p : T × T × T) := f (p.1,p.2.1) * f (p.1,p.2.2)
    have hg : Measurable g := by unfold g; fun_prop
    have hi : Integrable g := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,show g p = _ * _ from rfl,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hb _))
    have hh := integral_map (μ := volume) (f := g) (h r s t hst).measurable.aemeasurable
      hg.aestronglyMeasurable
    rw [(h r s t hst).map_eq, show (volume : Measure (T × T × T)) = volume.prod volume from rfl,integral_prod _ hi] at hh
    refine hh.symm.trans ?_
    have hx (u : T) : (∫ p : T × T, g (u,p)) = 0 :=
      (integral_prod_mul (fun v => f (u,v)) (fun v => f (u,v))).trans (by simp [he])
    simp [hx]
  have hs (r : ℤ) := sum_square I (F r)
    (fun s => hm.comp ((measurable_fst.prodMk measurable_snd.fst).comp
      (h r s (s+1) (by omega)).measurable)) (fun _ _ => hb _) (hv r)
  refine ⟨fun ω => (I.card:ℝ) * ∑ r ∈ I, (∑ s ∈ I, F r s ω)^2,
    (integrable_finsetSum I fun r _ => (hs r).1).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum _ fun r _ => (hs r).1]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => (hs r).2) (by positivity))
    simp; exact le_of_eq (by ring)
  · intro ω
    simpa [F] using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun r => ∑ s ∈ I, F r s ω)

def sampled (x y : ℤ → Ω → T) (S : Set (T × T)) (I : Finset ℤ) (ω : Ω) :=
  (∑ r ∈ I, ∑ s ∈ I, S.indicator (1 : T × T → ℝ) (x r ω, y s ω)) / (I.card:ℝ)^2

lemma variance (hxy : Joint x y) (hyx : Joint y x)
    {S : Set (T × T)} (h : MeasurableSet S) {I : Finset ℤ} (hI : I.Nonempty) :
    Measurable (sampled x y S I) ∧
    (∫ ω, (sampled x y S I ω - volume.real S)^2) ≤ 4 / I.card := by
  let f := S.indicator (1 : T × T → ℝ)
  let g (u : T) := ∫ v, f (u,v)
  have hf : Measurable f := measurable_one.indicator h
  have hg : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
  have eg (u) : g u = volume.real (Prod.mk u ⁻¹' S) :=
    integral_indicator_one (h.preimage (measurable_const.prodMk measurable_id))
  have hi : Integrable f (volume.prod volume) := (integrable_const _).indicator h
  have em : (∫ u, g u) = volume.real S :=
    (integral_prod _ hi).symm.trans (integral_indicator_one h)
  have hg' (u) : g u ∈ Set.Icc (0:ℝ) 1 := by rw [eg]; exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have hsub {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      |a-b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  obtain ⟨G,gi,gv,ge⟩ := centered I hxy (fun z => f z - g z.1)
    (by fun_prop) (fun _ => hsub (by simp [f,Set.indicator]; split <;> simp) (hg' _))
    (fun u => by
      have hh : Integrable (fun v => f (u,v)) := (integrable_const _).indicator
        (show MeasurableSet (Prod.mk u ⁻¹' S) from h.preimage (measurable_const.prodMk measurable_id))
      change (∫ v, f (u,v) - g u) = 0
      rw [integral_sub hh (integrable_const _)]
      simp [g])
  obtain ⟨H,hi',hv,he⟩ := centered I hyx (fun z => g z.2 - volume.real S)
    (by fun_prop) (fun _ => hsub (hg' _) ⟨measureReal_nonneg,measureReal_le_one⟩)
    (fun _ => by
      have hh : Integrable g := hi.integral_prod_left
      change (∫ v, g v - volume.real S) = 0
      rw [integral_sub hh (integrable_const _)]
      simp [em])
  constructor
  · have hmeas (r s) : Measurable (fun ω => (x r ω,y s ω)) :=
      (measurable_fst.prodMk measurable_snd.fst).comp (hxy r s (s+1) (by omega)).measurable
    unfold sampled
    exact (Finset.measurable_fun_sum _ fun r _ => Finset.measurable_fun_sum _
      fun s _ => hf.comp (hmeas r s)).div_const _
  have hp : (0:ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  apply le_trans (b := ∫ ω, 2 * (G ω + H ω) / ((I.card:ℝ)^2)^2)
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((gi.add hi').const_mul 2).div_const _)
    refine ae_of_all _ fun ω => ?_
    have a := ge ω
    have b := he ω
    rw [sum_comm] at b
    have aux {u v : ℝ} (hu : u^2 ≤ G ω) (hv : v^2 ≤ H ω) :
        (u+v)^2 ≤ 2*(G ω + H ω) := by nlinarith [sq_nonneg (u-v)]
    dsimp only
    rw [sampled,div_sub' (by positivity), div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (aux a b)
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,f]
    exact le_of_eq (by ring)
  · rw [integral_div,integral_const_mul,integral_add gi hi']
    apply le_trans (b := 2*((I.card:ℝ)^3 + (I.card:ℝ)^3) / ((I.card:ℝ)^2)^2)
    · gcongr
    exact le_of_eq (by field_simp; ring)

end Corners.Orbit
