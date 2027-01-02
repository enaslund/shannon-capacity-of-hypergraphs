module

public import Corners.Lattice.Probability
public import Corners.Ball.Limit

/-! # Lattice domains and the common-section supremum -/

public section
noncomputable section
namespace Corners
open MeasureTheory Set Real

variable {d : ℕ} {K : Set (Vec d)}

lemma Fundamental.to_lift {L : Vec d ≃L[ℝ] Vec d} (h : Fundamental L K) :
    ∃ a, Lift 1 a ∧ range a = L '' K := by
  obtain ⟨hm,⟨M,hb⟩,hi⟩ := h
  have hE : MeasurableSet (L '' K) := by
    rw [L.image_eq_preimage_symm]
    exact hm.preimage L.symm.continuous.measurable
  have hI : InjOn (project d) (L '' K) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg L (hi.injOn hu hv he)
  have hB : ∀ x ∈ L '' K, ‖x‖ ≤ ‖L.toContinuousLinearMap‖ * M := by
    rintro _ ⟨u,hu,rfl⟩
    exact (L.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _))
  obtain ⟨a,ha,e⟩ := Lattice.extend hE hI hB
  refine ⟨a,ha,Subset.antisymm ?_ (fun u hu => ⟨_,e u hu⟩)⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu,rfl⟩ := hi.surjOn (mem_univ x)
  have k : L u ∈ L '' K := mem_image_of_mem _ hu
  rw [e _ k]
  exact k

lemma domain_triples {L : Vec d ≃L[ℝ] Vec d} {A B C : Set (Vec d)}
    {a b c : Torus d → Vec d} (ha : Lift 1 a) (hb : Lift 1 b) (hc : Lift 1 c)
    (ea : range a = L '' A) (eb : range b = L '' B) (ec : range c = L '' C) :
    volume.real {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
      volume.real (sumsIn A B C) / volume.real A ^ 2 := by
  rw [← normalized_linear L,← ea,← eb,← ec,measureReal_def,section_triples ha hb hc,
    show volume.real (range a) = 1 by simp [measureReal_def,ha.domain_info.2],one_pow,div_one]
  rfl

lemma Tiles.bound (hK : Tiles K) : gamma K ≤ v₀ d := by
  obtain ⟨_,hK⟩ := hK
  obtain ⟨a,ha,ea⟩ := hK.to_lift
  rw [gamma,← domain_triples ha ha ha ea ea ea]
  exact (best_spec (empty_common d)).mp le_rfl _
    (measurableSet_eq_fun ((ha.1.comp measurable_fst).add (ha.1.comp measurable_snd))
      (ha.1.comp (measurable_fst.add measurable_snd))) ⟨a,ha,fun _ _ h => h⟩

theorem alpha_eq (hd : 0 < d) : alpha d = v₀ d ^ (d⁻¹ : ℝ) := by
  let U : Set ℝ := {t | ∃ K : Set (Vec d), Tiles K ∧ volume K = 1 ∧ t = gamma K ^ (d⁻¹ : ℝ)}
  have h0 := (lift_canonical 1 d).domain_info
  have hc : gamma (range (canonical 1 d)) ^ (d⁻¹ : ℝ) ∈ U := ⟨_,h0.1,h0.2,rfl⟩
  have ub : v₀ d ^ (d⁻¹ : ℝ) ∈ upperBounds U := by
    rintro _ ⟨K,hK,_,rfl⟩
    exact Real.rpow_le_rpow (by unfold gamma; positivity) hK.bound (by positivity)
  have hn : 0 ≤ alpha d := (Real.rpow_nonneg (by unfold gamma; positivity) _).trans
    (le_csSup ⟨_,ub⟩ hc)
  apply le_antisymm (csSup_le ⟨_,hc⟩ ub)
  apply le_of_pow_le_pow_left₀ hd.ne' hn
  rw [Real.rpow_inv_natCast_pow (v₀_bounds d).1 hd.ne']
  apply (best_spec (empty_common d)).mpr
  rintro S _ ⟨a,ha,he⟩
  have h := ha.domain_info
  have hj : gamma (range a) ^ (d⁻¹ : ℝ) ≤ alpha d :=
    le_csSup ⟨_,ub⟩ ⟨_,h.1,h.2,rfl⟩
  have hg : 0 ≤ gamma (range a) := by unfold gamma; positivity
  have hk := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hj d
  rw [Real.rpow_inv_natCast_pow hg hd.ne'] at hk
  refine le_trans ?_ hk
  rw [gamma,show volume.real (range a) = 1 by simp [measureReal_def,h.2],one_pow,
    div_one,measureReal_def,measureReal_def,← section_triples ha ha ha]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => he _ _ hz)

end Corners
