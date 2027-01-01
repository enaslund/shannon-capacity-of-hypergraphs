module

public import Shannon.Shell

@[expose] public section

/-!
# Finite sets of integers

The averaging parameters are the rotation and its starting point.
Choose the rotation to avoid all short returns up to time N, then
choose the starting point to obtain at least the expected count.
-/

namespace Shannon
noncomputable section
open MeasureTheory Finset
open scoped Classical

variable {n N q : ℕ} {η : ℝ}

lemma avoid_returns (n : ℕ) (hq : 0 < q) (hη : 0 < η)
    (h : (N:ℝ) * (2*η)^n < 1) :
    ∃ α : Torus n, ∀ r : ℕ, 0 < r → r ≤ N → η < ‖q • r • α‖ := by
  let B : Set (Torus n) := Set.univ.pi (fun _ => Metric.closedBall 0 η)
  have hb : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_closedBall)
  have hv : volume.real B ≤ (2*η)^n := by
    unfold B
    rw [pi_volume, measureReal_def, AddCircle.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
  let S (r : ℕ) := (fun x : Torus n => (q*r) • x) ⁻¹' B
  have hu (r) (hr : r ∈ Icc 1 N) : volume.real (S r) ≤ (2*η)^n := by
    have hq' := Nat.mul_pos hq (mem_Icc.mp hr).1
    have hp : MeasurePreserving (fun x : Torus n => (q*r) • x) :=
      volume_preserving_pi (f := fun _ : Fin n => (fun x : UnitAddCircle => (q*r) • x))
        (fun _ => nsmul_preserves hq')
    exact (hp.measureReal_preimage hb.nullMeasurableSet).trans_le hv
  have ht := (measureReal_biUnion_finset_le (μ := volume) (Icc 1 N) S).trans (sum_le_sum hu)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at ht
  have hne : (⋃ r ∈ Icc 1 N, S r)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro he
    rw [he,probReal_univ] at ht
    exact h.not_ge ht
  obtain ⟨α,hα⟩ := hne
  refine ⟨α,fun r hr hr' => lt_of_not_ge fun hn => hα ?_⟩
  rw [smul_smul] at hn
  refine Set.mem_iUnion₂.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,?_⟩
  intro i _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hη.le).mp hn i

theorem SmallSteps.integers {K : Set (Torus n)} (h : SmallSteps q η K)
    (hq : 0 < q) (hK : MeasurableSet K) (hη : 0 < η)
    (he : (N:ℝ)*(2*η)^n < 1) : N * volume.real K ≤ rothNumberNat N := by
  obtain ⟨α,hα⟩ := avoid_returns n hq hη he
  let f := K.indicator (1 : Torus n → ℝ)
  have hi : Integrable f := (integrable_const _).indicator hK
  obtain ⟨t,ht⟩ := exists_integral_le
    (integrable_finsetSum (range N) (fun i _ => hi.comp_add_left (i • α)))
  rw [integral_finsetSum _ (fun i _ => hi.comp_add_left (i • α))] at ht
  simp_rw [integral_add_left_eq_self] at ht
  rw [sum_const,card_range,nsmul_eq_mul,show (∫ y, f y) = volume.real K from
    integral_indicator_one hK] at ht
  let A := (range N).filter (fun i => i • α + t ∈ K)
  have hh (i) (h : i ∈ A) := mem_filter.mp h
  have hp : ThreeAPFree (A : Set ℕ) := by
    intro i hi j hj k hk e
    have hy := h (hh i hi).2 (hh j hj).2 (hh k hk).2 (by
      rw [add_add_add_comm,add_add_add_comm _ t,← add_smul,← add_smul,e])
    rw [add_sub_add_right_eq_sub] at hy
    have hi' := mem_range.mp (hh i hi).1
    have hj' := mem_range.mp (hh j hj).1
    rcases le_total j i with hji|hij
    · by_contra hn
      have hb := hα (i-j) (by omega) (by omega)
      rw [sub_nsmul _ hji,← sub_eq_add_neg] at hb
      exact hb.not_ge hy.le
    · by_contra hn
      have hb := hα (j-i) (by omega) (by omega)
      rw [sub_nsmul _ hij,← sub_eq_add_neg,← neg_sub,smul_neg,norm_neg] at hb
      exact hb.not_ge hy.le
  have hle : A.card ≤ rothNumberNat N :=
    hp.le_rothNumberNat A (fun i hi => mem_range.mp (hh i hi).1) rfl
  apply le_trans _ (Nat.cast_le.mpr hle)
  apply ht.trans_eq
  unfold A
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i • α + t ∈ K <;> simp [f,h]

/-- Explicit estimate without taking any limits in N. -/
theorem behrend_finite {E : Set (Torus n)} (hn : 0 < n) (hq : 0 < q)
    (hE : MeasurableSet E) (h : Lifts q E) (hN : 0 < N) :
    (N:ℝ) * volume.real E ≤ (1+16*n*((N:ℝ)^((n:ℝ)⁻¹))^2) * rothNumberNat N := by
  let a : ℝ := (N:ℝ)^((n:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have he : (N:ℝ)*(2*(1/(4*a)))^n < 1 := by
    rw [show 2*(1/(4*a)) = (1/2)/a by ring,div_pow,
      show a^n = N from Real.rpow_inv_natCast_pow (by positivity) hn.ne',
      mul_div_cancel₀ _ (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  obtain ⟨K,_,hK,hv,hs⟩ := h.shell hE (by positivity : 0 < 1/(4*a))
  have ht := hs.integers hq hK (by positivity) he
  have h₁ : 1+n/(1/(4*a))^2 = 1+16*n*a^2 := by rw [div_pow]; field_simp; ring
  rw [h₁] at hv
  apply le_trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem behrend_power {a : ℝ} (ha : 0 < a) (h : a < cT) :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 0 < N → 0 < n →
      (N:ℝ) * (C * a^n) ≤ (1+16*n*((N:ℝ)^((n:ℝ)⁻¹))^2) * rothNumberNat N := by
  obtain ⟨d,q,E,hd,hq,hE,hL,hr⟩ := exists_lifts h
  refine ⟨(1/2)^d,by positivity,fun N n hN hn => ?_⟩
  obtain ⟨F,hF,hF',hv⟩ := hL.pad hd hq hE n
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hv) (Nat.cast_nonneg _))
    (behrend_finite hn hq hF hF' hN)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.le _) (by positivity)

end
end Shannon
