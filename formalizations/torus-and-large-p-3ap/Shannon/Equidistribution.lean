module

public import Shannon.Density

@[expose] public section

/-!
# Symmetric orbit averages

Translation by one step only changes the boundary terms.
Uniform continuity extends asymptotic invariance to every translation.
Integrating over translations identifies the limit.
-/

namespace Shannon.Density
noncomputable section
open Filter Topology Finset MeasureTheory

variable {n : ℕ} {θ : Torus n} {f : Torus n → ℝ}

def visit (f : Torus n → ℝ) (θ x : Torus n) (m : ℕ) :=
  avg (fun j => f (j • θ + x)) m

lemma avg_diff {a b : ℤ → ℝ} {C : ℝ} (h : ∀ j, |a j - b j| ≤ C) (m : ℕ) :
    |avg a m - avg b m| ≤ C := by
  unfold avg
  rw [← sub_div,← sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*m+1),
    div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ => h j)).trans
  rw [sum_const,nsmul_eq_mul,count,mul_comm]

lemma shift (hb : ∀ x, f x ∈ Set.Icc 0 1) (θ x : Torus n) :
    Tendsto (fun m => visit f θ (θ+x) m - visit f θ x m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (vanish 1)
    (fun _ => abs_nonneg _) ?_
  intro m
  have hh (j : ℤ) : j • θ + (θ+x) = (j+1) • θ + x := by
    rw [add_smul,one_smul,add_assoc]
  simp only [Function.comp_apply,visit,avg,hh]
  rw [← sub_div,← sum_sub_distrib,diff (fun j => f (j • θ + x)),
    abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*m+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (hb _).1 |>.trans (hb _).2,
    sub_le_self _ (hb _).1 |>.trans (hb _).2⟩

lemma shifts (hb : ∀ x, f x ∈ Set.Icc 0 1) (θ : Torus n) (j : ℤ) :
    Tendsto (fun m => visit f θ (j • θ) m - visit f θ 0 m) atTop (𝓝 0) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    simpa only [add_smul,one_smul,add_comm ((i:ℤ) • θ),sub_add_sub_cancel,zero_add] using
      (shift hb θ ((i:ℤ) • θ)).add ih
  | pred i ih =>
    have h := shift hb θ ((-(i:ℤ)-1) • θ)
    rw [show θ + (-(i:ℤ)-1) • θ = (-(i:ℤ)) • θ by rw [sub_smul, one_smul]; abel] at h
    simpa only [sub_sub_sub_cancel_left,sub_self] using ih.sub h

lemma invariant (ht : Generic θ) (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc 0 1)
    (x : Torus n) :
    Tendsto (fun m => visit f θ x m - visit f θ 0 m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hf'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp ht x δ hδ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (shifts hb θ j) (ε/2) (half_pos hε)
  refine ⟨N,fun m hm => ?_⟩
  have h (i : ℤ) : |f (i • θ + x) - f (i • θ + j • θ)| ≤ ε/2 :=
    (Real.dist_eq _ _).symm.le.trans (hf' (by rwa [dist_add_left])).le
  have ha : |visit f θ x m - visit f θ (j • θ) m| ≤ ε/2 := avg_diff h m
  have he := hN m hm
  rw [Real.dist_eq,sub_zero] at he ⊢
  exact (abs_sub_le _ (visit f θ (j • θ) m) _).trans_lt (by linarith)

theorem orbit_avg (ht : Generic θ) (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc 0 1) :
    Tendsto (avg (fun i => f (i • θ))) atTop (𝓝 (∫ x, f x)) := by
  let g (m) (x) := visit f θ x m - visit f θ 0 m
  have hg (m) : Continuous (g m) := by
    unfold g visit avg
    fun_prop
  have hh (m) : ∀ᵐ x, ‖g m x‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    apply avg_diff (C := 1)
    exact fun j => abs_sub_le_iff.mpr ⟨sub_le_self _ (hb _).1 |>.trans (hb _).2,
      sub_le_self _ (hb _).1 |>.trans (hb _).2⟩
  have hl := tendsto_integral_of_dominated_convergence (F := g) (f := fun _ => 0)
    (fun _ => 1) (fun m => (hg m).aestronglyMeasurable) (integrable_const _) hh
    (Eventually.of_forall (invariant ht hf hb))
  have hint (i : ℤ) : Integrable (fun x => f (i • θ + x)) :=
    (hf.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eg (m) : ∫ x, g m x = (∫ x, f x) - avg (fun i => f (i • θ)) m := by
    have vi : Continuous (fun x => visit f θ x m) := by unfold visit avg; fun_prop
    unfold g
    rw [integral_sub (vi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_const]
    simp only [visit, avg, measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,add_zero,integral_div]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp_rw [integral_add_left_eq_self]
    rw [sum_const,nsmul_eq_mul,count,mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [eg,integral_zero] at hl
  simpa using (tendsto_const_nhds (x := ∫ x, f x)).sub hl

end
end Shannon.Density
