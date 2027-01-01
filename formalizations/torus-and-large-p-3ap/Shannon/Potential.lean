module

public import Shannon.Compact

@[expose] public section

/-!
# The potential criterion for torus capacity

Fix the separation of a surviving step before taking powers. The
resulting layer loss is linear in the number of copies. After removing
it one can let the separation tend to zero with q unchanged.
-/

namespace Shannon
noncomputable section
open Set Finset MeasureTheory Filter Topology

variable {q d : ℕ} {E : Set (Torus d)} {f : Torus d → ℝ}

theorem half_le_cT : 1/2 ≤ cT := by
  have h := (half_lifts 1 1).rate one_pos one_pos (halfBox_measurable 1 1)
  simpa [halfBox_volume one_pos] using h

lemma cT_pos : 0 < cT := lt_of_lt_of_le (by norm_num) half_le_cT

lemma Lifts.volume_le (h : Lifts q E) (hd : 0 < d) (hq : 0 < q) (hE : MeasurableSet E) :
    volume.real E ≤ cT ^ d := by
  have hh := pow_le_pow_left₀ (by positivity) (h.rate hd hq hE) d
  rwa [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'] at hh

lemma Potential.layers (h : Potential q E f) (hc : IsCompact E)
    (hf : ContinuousOn f E) (hm : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ n : ℕ, ∃ K : Set (Torus (n*d)), MeasurableSet K ∧
      volume.real E ^ n ≤ ((n:ℝ)*L+1) * volume.real K ∧ SmallSteps q η K := by
  obtain ⟨c,hc',gap⟩ := h.gap hc hf hη
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf
  obtain ⟨L,hL⟩ := exists_nat_gt (2*|B|/(c/2))
  refine ⟨L,fun n => ?_⟩
  let a (x : Torus (n*d)) (i) := f (groupT n d x i) + |B|
  let g (x) := ∑ i, a x i
  have hg : Measurable g := by
    have hp := (groupT_preserves n d).measurable
    unfold g a
    fun_prop
  have hb (x) (hx : x ∈ tensor n E) (i) : a x i ∈ Set.Icc 0 (2*|B|) := by
    have hi := hB _ (mem_tensor.mp hx i)
    rw [Real.norm_eq_abs] at hi
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hi.trans (le_abs_self B))
    unfold a
    constructor <;> linarith
  have bound (x) (hx : x ∈ tensor n E) : g x ∈ Set.Icc 0 ((n:ℝ)*(2*|B|)) := by
    refine ⟨sum_nonneg fun i _ => (hb x hx i).1,?_⟩
    simpa using sum_le_sum (s := Finset.univ) (fun i _ => (hb x hx i).2)
  obtain ⟨K,hK,hM,hV,hg'⟩ := slab (tensor_measurable n hc.measurableSet) hg
    (by positivity) (half_pos hc') bound
  rw [tensor_volume n hc.measurableSet] at hV
  refine ⟨K,hM,hV.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg),?_⟩
  · rw [mul_div_assoc,add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hL.le (by positivity)) 1
  intro x hx y hy z hz e
  apply (pi_norm_lt_iff hη).mpr
  intro j
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hh (k : Fin n) : groupT n d x k + groupT n d z k =
      groupT n d y k + groupT n d y k := congrFun (congrArg (groupT n d) e) k
  have he (k) (_ : k ∈ Finset.univ) : 0 ≤ a x k+a z k-2*a y k := by
    have hle := (h (mem_tensor.mp (hK hx) k) (mem_tensor.mp (hK hy) k)
      (mem_tensor.mp (hK hz) k) (hh k)).1
    unfold a
    linarith
  have hl := single_le_sum he (mem_univ i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at hl
  have hv : a x i+a z i-2*a y i < c := by
    have h₁ := hg' x hx y hy
    have h₂ := hg' z hz y hy
    unfold g at h₁ h₂
    linarith
  have hi : ‖q • (groupT n d x i - groupT n d y i)‖ < η := by
    by_contra! hh'
    have := gap _ (mem_tensor.mp (hK hx) i) _ (mem_tensor.mp (hK hy) i)
      _ (mem_tensor.mp (hK hz) i) (hh i) hh'
    unfold a at hv
    linarith
  exact (pi_norm_lt_iff hη).mp hi j

theorem Potential.compact_le (h : Potential q E f) (hd : 0 < d) (hq : 0 < q)
    (hc : IsCompact E) (hf : ContinuousOn f E) (hm : Measurable f) :
    volume.real E ≤ cT^d := by
  suffices ht : ∀ η : ℝ, 0 < η → η < 1/2 → (1-2*η)^d * volume.real E ≤ cT^d by
    have h₀ : Continuous (fun η : ℝ => (1-2*η)^d * volume.real E) := by fun_prop
    have h' := h₀.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto
    simpa using le_of_tendsto h' (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))
      fun η hη => ht _ hη.1 hη.2)
  intro η hη hη'
  obtain ⟨L,hL⟩ := h.layers hc hf hm hη
  apply DirectedOrder.remove_linear (pow_pos cT_pos d) L
  intro n hn
  obtain ⟨K,hK,hv,hs⟩ := hL n
  obtain ⟨A,hA,hA',ht⟩ := hs.trim hq hK hη hη'
  have hl := ht.trans (hA'.volume_le (Nat.mul_pos hn hd) hq hA)
  rw [mul_pow,← pow_mul,mul_comm d n,← pow_mul,mul_comm d n]
  apply le_trans (mul_le_mul_of_nonneg_left hv
    (pow_nonneg (by linarith : 0 ≤ 1-2*η) _))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem Potential.volume_le (h : Potential q E f) (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) (hf : Measurable f) : volume.real E ≤ cT^d := by
  by_contra! hh
  obtain ⟨K,hK,hc,hf',he⟩ := compact_readings hE hf (pow_pos cT_pos d).le hh
  exact he.not_ge ((h.mono hK).compact_le hd hq hc hf' hf)

theorem Potential.rate (h : Potential q E f) (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) (hf : Measurable f) : volume.real E ^ (d⁻¹ : ℝ) ≤ cT := by
  apply le_of_pow_le_pow_left₀ hd.ne' cT_pos.le
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
  exact h.volume_le hd hq hE hf

end
end Shannon
