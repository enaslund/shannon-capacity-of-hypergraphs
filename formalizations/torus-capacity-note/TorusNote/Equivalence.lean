module

public import TorusNote.Transfer
public import Shannon.Rotation

@[expose] public section

/-!
## The integer characterization of torus capacity

The lower bound from a single integer example has no loss in the base
other than 1-δ. Taking δ to zero proves maximality in the original
definition, with symmetric natural density and all sufficiently large n.
-/

noncomputable section
namespace TorusNote
open Shannon Filter MeasureTheory
open scoped Topology

variable {A : Set ℤ} {β δ l : ℝ} {n : ℕ} {θ : Torus n}

lemma HasDensity.nonneg (h : HasDensity A β) : 0 ≤ β :=
  ge_of_tendsto h (Eventually.of_forall (fun _ => by positivity))

/-- Quantitative converse, valid throughout 0 < δ < 1. -/
theorem single_example (hn : 0 < n) (hδ : 0 < δ) (hd : δ < 1) (hA : HasDensity A β)
    (hθ : Generic θ) (hs : StepBound A θ δ) :
    (1-δ) * β ^ (n⁻¹ : ℝ) ≤ cT := by
  apply le_of_pow_le_pow_left₀ hn.ne' cT_pos.le
  rw [mul_pow, Real.rpow_inv_natCast_pow hA.nonneg hn.ne']
  let F (r : ℝ) := (1-(δ+6*r))^n * (β-r)
  have hF : ContinuousAt F 0 := by unfold F; fun_prop
  have hz : F 0 = (1-δ)^n * β := by simp [F]
  rw [← hz]
  apply le_of_tendsto (hF.continuousWithinAt (s := Set.Ioi 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (1-δ)/6 by linarith)] with r hr
  have he : δ+6*r < 1 := by linarith [hr.2]
  obtain ⟨q,K,hq,hK,hv,hstep⟩ := transfer hδ hA hθ hs hr.1 hr.1
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (sub_nonneg.mpr he.le) n)).trans
    (sharp_mass hn hstep hq hK (by linarith [hr.1]) he)

theorem Admissible.le (h : Admissible l) : l ≤ cT := by
  rcases h.1.1.eq_or_lt with h0|hl
  · exact h0 ▸ cT_pos.le
  let F (δ : ℝ) := (1-δ)*(l-δ)
  have hf : ContinuousAt F 0 := by unfold F; fun_prop
  rw [show l = F 0 by simp [F]]
  apply le_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT hl] with δ hd
  obtain ⟨n,hn,A,θ,b,ha,hb,hθ,hs⟩ := ((eventually_gt_atTop 0).and (h.2 δ hd.1 hd.2)).exists
  have hδ := hd.2.trans_le h.1.2
  apply le_trans _ (single_example hn hd.1 hδ ha hθ hs)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hδ.le)
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg ha.nonneg _)
  rwa [Real.rpow_inv_natCast_pow ha.nonneg hn.ne']

/-- The main equivalence. The maximum is attained at the torus supremum. -/
theorem equivalence : IsGreatest {l : ℝ | Admissible l} cT :=
  ⟨admissible_cT,fun _ h => Admissible.le h⟩

theorem integer_supremum : sSup {l : ℝ | Admissible l} = cT :=
  equivalence.csSup_eq

/-- Agreement with the integer rate predicate of the related formalization. -/
theorem admissible_iff : Admissible l ↔ l ∈ Set.Icc (0:ℝ) 1 ∧ IntegerRate l := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,fun δ hd hδ => ?_⟩
    filter_upwards [h δ hd hδ] with n hn
    obtain ⟨A,θ,b,ha,hb,hθ,hs⟩ := hn
    exact ⟨θ,A,b,hθ,ha,hb,hs⟩
  · rintro ⟨hl,h⟩
    refine ⟨hl,fun δ hd hδ => ?_⟩
    filter_upwards [h δ hd hδ] with n hn
    obtain ⟨θ,A,b,hθ,ha,hb,hs⟩ := hn
    exact ⟨A,θ,b,ha,hb,hθ,hs⟩

theorem admissible_iff_le : Admissible l ↔ 0 ≤ l ∧ l ≤ cT := by
  refine ⟨fun h => ⟨h.1.1,h.le⟩,?_⟩
  rintro ⟨hl,hu⟩
  exact admissible_iff.mpr ⟨⟨hl,hu.trans cT_le_one⟩,integer_rate hu⟩

end TorusNote
