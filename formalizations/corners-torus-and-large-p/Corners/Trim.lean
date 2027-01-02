module

public import Corners.PrimeBounds
import Mathlib.Tactic.Ring

/-!
# Trimming a translated torus block

The averaging argument is adapted from Shannon.Trim (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Corners
open Set MeasureTheory Filter Topology

lemma average_sections {T X : Type} [MeasureSpace T] [MeasureSpace X]
    [IsProbabilityMeasure (volume : Measure T)] [IsFiniteMeasure (volume : Measure X)]
    {S : Set (T × X)} (h : MeasurableSet S) :
    ∃ t, (∫ x, volume.real ((fun t => (t,x)) ⁻¹' S)) ≤ volume.real (Prod.mk t ⁻¹' S) := by
  have hf : Integrable (S.indicator (1 : T × X → ℝ)) (volume.prod volume) :=
    (integrable_const _).indicator h
  obtain ⟨t,ht⟩ := exists_integral_le hf.integral_prod_left
  rw [← integral_prod _ hf, integral_prod_symm _ hf] at ht
  have eq (x : X) : (∫ t, S.indicator (1 : T × X → ℝ) (t,x)) =
      volume.real ((fun t => (t,x)) ⁻¹' S) :=
    integral_indicator_one (h.preimage (measurable_id.prodMk measurable_const))
  simp_rw [eq] at ht
  refine ⟨t,ht.trans_eq ?_⟩
  exact integral_indicator_one (h.preimage (measurable_const.prodMk measurable_id))

lemma translated_box {d : ℕ} {K B : Set (Torus d × Torus d)} (hK : MeasurableSet K) (hB : MeasurableSet B) :
    ∃ t, volume.real B * volume.real K ≤ volume.real (B ∩ (t + ·) ⁻¹' K) := by
  let S : Set ((Torus d × Torus d) × (Torus d × Torus d)) := Prod.snd ⁻¹' B ∩ (fun x => x.1+x.2) ⁻¹' K
  have hm : MeasurableSet S :=
    (hB.preimage measurable_snd).inter (hK.preimage (by fun_prop))
  obtain ⟨t,ht⟩ := average_sections hm
  have hh (x) : volume.real ((fun t => (t,x)) ⁻¹' S) =
      B.indicator (fun _ => volume.real K) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have he : (fun t => (t,x)) ⁻¹' S = (· + x) ⁻¹' K := by ext; simp [S,hx]
      exact he ▸ (measurePreserving_add_right volume x).measureReal_preimage hK.nullMeasurableSet
    · have he : (fun t => (t,x)) ⁻¹' S = ∅ := by ext; simp [S,hx]
      simp [he,hx]
  simp_rw [hh] at ht
  rw [integral_indicator_const _ hB,smul_eq_mul] at ht
  exact ⟨t,ht⟩

lemma mk_preserves : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle))
    (volume.restrict (Ico (0:ℝ) 1)) volume := by
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa using AddCircle.measurePreserving_mk (1:ℝ) 0

lemma rep_preserves : MeasurePreserving rep volume (volume.restrict (Ico 0 1)) := by
  refine ⟨measurable_rep, ?_⟩
  rw [← mk_preserves.map_eq, Measure.map_map measurable_rep mk_preserves.measurable]
  have h : rep ∘ (fun r : ℝ => (r : UnitAddCircle)) =ᵐ[volume.restrict (Ico 0 1)] id :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ ht => rep_coe ht
  rw [Measure.map_congr h,Measure.map_id]

def box (q d : ℕ) (a : ℝ) : Set (Torus d) :=
  Set.univ.pi fun _ => (fun t : UnitAddCircle => rep (q • t)) ⁻¹' Ico 0 a

lemma box_measurable (q d : ℕ) (a : ℝ) : MeasurableSet (box q d a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico.preimage (by fun_prop)

variable {d q : ℕ} {η a B : ℝ} {S : Block d}

lemma box_volume (hq : 0 < q) (d : ℕ) (ha : a ∈ Icc (0:ℝ) 1) :
    volume.real (box q d a) = a^d := by
  have he : volume ((fun t : UnitAddCircle => rep (q • t)) ⁻¹' Ico 0 a) = ENNReal.ofReal a := by
    have hh := (rep_preserves.comp (nsmul_preserves hq)).measure_preimage
      (measurableSet_Ico (a := 0) (b := a)).nullMeasurableSet
    rw [Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Ico_subset_Ico_right ha.2),Real.volume_Ico,sub_zero] at hh
    exact hh
  rw [box,measureReal_def,volume_pi, Measure.pi_pi]
  simp only [he, Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.1]

lemma trim_eq {x y u : UnitAddCircle} (h : ‖u‖ < η)
    (hx : rep x ∈ Ico (0:ℝ) (1-η)) (hx' : rep (x+u) ∈ Ico (0:ℝ) (1-η))
    (hy : rep y ∈ Ico (0:ℝ) (1-η)) (hy' : rep (y+u) ∈ Ico (0:ℝ) (1-η)) :
    rep (x+u) - rep x = rep (y+u) - rep y := by
  obtain ⟨r,hr,hr'⟩ := short_rep h
  have H (z : UnitAddCircle) (hz : rep z ∈ Ico (0:ℝ) (1-η))
      (hz' : rep (z+u) ∈ Ico (0:ℝ) (1-η)) : rep (z+u) - rep z = r := by
    apply sub_eq_zero.mp
    apply short_zero
    · rw [AddCircle.coe_sub,AddCircle.coe_sub,coe_rep,coe_rep,hr]
      abel
    · obtain ⟨h₁,h₂⟩ := abs_lt.mp hr'
      exact abs_lt.mpr ⟨by linarith [hz'.1,hz.2],by linarith [hz.1,hz'.2]⟩
  exact (H x hx hx').trans (H y hy hy').symm

theorem Small.trim (h : Small q η S) (hq : 0 < q) (hS : MeasurableSet S)
    (hη : 0 < η) (he : η < 1) :
    ∃ P : Block d, MeasurableSet P ∧ Steps q P ∧
      ((1-η)^d)^2 * volume.real S ≤ volume.real P := by
  let B := box q d (1-η)
  have hb : MeasurableSet B := box_measurable _ _ _
  obtain ⟨t,ht⟩ := translated_box hS (hb.prod hb)
  have hv : volume.real B = (1-η)^d := box_volume hq d ⟨by linarith,by linarith⟩
  rw [show volume.real (B ×ˢ B) = volume.real B * volume.real B from measureReal_prod_prod B B,hv,← sq] at ht
  refine ⟨_, (hb.prod hb).inter (hS.preimage (measurable_const.add measurable_id)), ?_, ht⟩
  intro x y u h₁ h₂ h₃ i
  have hnorm := h (t.1+x) (t.2+y) u h₁.2 (by
    rw [add_assoc]; exact h₂.2) (by rw [add_assoc]; exact h₃.2)
  rw [Pi.add_apply,Pi.add_apply,smul_add,smul_add]
  refine trim_eq ((pi_norm_lt_iff hη).mp hnorm i) (h₁.1.1 i (mem_univ _)) ?_
    (h₁.1.2 i (mem_univ _)) ?_
  · rw [← smul_add]
    exact h₂.1.1 i (mem_univ _)
  · rw [← smul_add]
    exact h₃.1.2 i (mem_univ _)

theorem Height.bound (h : Height q B S) (hd : 0 < d) (hq : 0 < q)
    (hb : 0 ≤ B) (hS : MeasurableSet S) : volume.real S ≤ cLift^d := by
  have ht : Tendsto (fun η : ℝ => ((1-η)^d)^2 * volume.real S)
      (𝓝[>] 0) (𝓝 (volume.real S)) := by
    have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow d).pow 2).mul_const
      (volume.real S)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with η hη he
  change 0 < η at hη
  refine drop_linear (A := B/η^2) (pow_nonneg cLift_nonneg d) ?_
  intro k hk
  obtain ⟨K,_,hm,hvol,hs⟩ := (h.tensor k).shell (tensor_measurable k hS) (by positivity) hη
  obtain ⟨P,hP,hsteps,hb'⟩ := hs.trim hq hm hη he
  have htop := hb'.trans (volume_le_lift (Nat.mul_pos hk hd) hP ⟨q,hq,hsteps⟩)
  rw [tensor_volume k hS, mul_div_assoc] at hvol
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul, ← pow_mul (1-η), Nat.mul_comm d k,
    ← pow_mul cLift, Nat.mul_comm d k]
  refine (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left htop (by positivity)

theorem sum_le_lift : cSum ≤ cLift := by
  unfold cSum
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  apply le_of_pow_le_pow_left₀ hd.ne' cLift_nonneg
  rw [Real.rpow_inv_natCast_pow (v_bounds d).1 hd.ne']
  apply (best_spec (empty_common d).sums).mpr
  intro S hS hs
  obtain ⟨_,_,hq,hb,he⟩ := hs.height
  exact he.bound hd hq hb hS

theorem free_eq : cFree = cLift := by
  have hp (n : ℕ) := (empty_steps n).free
  apply le_antisymm
  · refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    apply le_of_pow_le_pow_left₀ hn.ne' cLift_nonneg
    rw [Real.rpow_inv_natCast_pow (best_bounds (hp n)).1 hn.ne']
    apply (best_spec (hp n)).mpr
    intro U hU h
    obtain ⟨_,_,hq,hb,he⟩ := h.height
    exact he.bound hn hq hb hU
  · refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    have h : w n ≤ best (@FreeSteps n) := (best_spec (empty_steps n)).mpr
      fun U hU hs => (best_spec (hp n)).mp le_rfl U hU hs.free
    refine (Real.rpow_le_rpow (w_bounds n).1 h (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)).trans ?_
    refine le_csSup ?_ ⟨n,hn,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨k,_,rfl⟩
    exact Real.rpow_le_one (best_bounds (hp k)).1 (best_bounds (hp k)).2 (by positivity)

end Corners
