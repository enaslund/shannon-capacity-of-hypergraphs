module

public import Shannon.Tensor

@[expose] public section

/-!
# Slicing a bounded function

The layer has width η² for the Euclidean energy, so the cost of
requiring all steps smaller than η is at most 1 + n/η².
-/

namespace Shannon
noncomputable section
open MeasureTheory Set Finset

lemma slab {α : Type} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {E : Set α} (hE : MeasurableSet E) {f : α → ℝ} (hf : Measurable f)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hb : ∀ x ∈ E, f x ∈ Set.Icc 0 B) :
    ∃ K ⊆ E, MeasurableSet K ∧ volume.real E ≤ (1+B/η) * volume.real K ∧
      ∀ x ∈ K, ∀ y ∈ K, f x - f y < η := by
  let n := ⌊B/η⌋₊ + 1
  let parts (i : Fin n) := E ∩ f ⁻¹' Set.Ico (i.val*η) ((i.val+1)*η)
  have hc : E ⊆ ⋃ i, parts i := by
    intro x hx
    have hi : ⌊f x/η⌋₊ < n := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hb x hx).2 hη.le))
    exact Set.mem_iUnion.mpr ⟨⟨_,hi⟩,hx,(le_div_iff₀ hη).mp
      (Nat.floor_le (div_nonneg (hb x hx).1 hη.le)),(div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)⟩
  obtain ⟨i,_,hi⟩ := exists_max_image Finset.univ (fun i => volume.real (parts i)) univ_nonempty
  refine ⟨parts i,Set.inter_subset_left,hE.inter (measurableSet_Ico.preimage hf),?_,?_⟩
  · apply (measureReal_mono hc).trans
    apply (measureReal_iUnion_fintype_le parts).trans
    apply (sum_le_sum hi).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    unfold n
    push_cast
    linarith [Nat.floor_le (div_nonneg hB hη.le)]
  · rintro x ⟨_,_,hx⟩ y ⟨_,hy,_⟩
    linarith

variable {q n : ℕ} {η : ℝ}

def SmallSteps (q : ℕ) (η : ℝ) (E : Set (Torus n)) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → ∀ ⦃z⦄, z ∈ E → x+z = y+y →
    ‖q • (x-y)‖ < η

theorem Lifts.shell {E : Set (Torus n)} (h : Lifts q E)
    (hE : MeasurableSet E) (hη : 0 < η) :
    ∃ K ⊆ E, MeasurableSet K ∧ volume.real E ≤ (1+n/η^2) * volume.real K ∧ SmallSteps q η K := by
  obtain ⟨K,hK,hM,hv,hf⟩ := slab hE (energy_measurable q n) (Nat.cast_nonneg n)
    (pow_pos hη 2) (fun x _ => ⟨energy_nonneg _ _,energy_le _ _⟩)
  refine ⟨K,hK,hM,hv,?_⟩
  intro x hx y hy z hz he
  apply (pi_norm_lt_iff hη).mpr
  intro i
  have ed := h.energy_defect (hK hx) (hK hy) (hK hz) he i
  have hd : (frac (q • x i) - frac (q • y i)) ^ 2 < η^2 :=
    by linarith [hf x hx y hy,hf z hz y hy]
  have hh := norm_coe_le (frac (q • x i) - frac (q • y i))
  rw [AddCircle.coe_sub,coe_frac,coe_frac,← smul_sub] at hh
  apply hh.trans_lt
  exact (sq_lt_sq.mp hd).trans_eq (abs_of_pos hη)

/-- A witness at any rate below cT gives the same dilation in every dimension. -/
theorem shells {a : ℝ} (ha : 0 < a) (h : a < cT) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧ ∀ (n : ℕ) (η : ℝ), 0 < η →
      ∃ K : Set (Torus n), MeasurableSet K ∧
        C * a^n ≤ (1+n/η^2) * volume.real K ∧ SmallSteps q η K := by
  obtain ⟨d,q,E,hd,hq,hE,hL,hr⟩ := exists_lifts h
  refine ⟨q,(1/2)^d,hq,by positivity,fun n η hη => ?_⟩
  obtain ⟨F,hF,hF',hFv⟩ := hL.pad hd hq hE n
  obtain ⟨K,_,hK,hv,hs⟩ := hF'.shell hF hη
  exact ⟨K,hK,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.le n)
    (by positivity)).trans (hFv.trans hv),hs⟩

end
end Shannon
