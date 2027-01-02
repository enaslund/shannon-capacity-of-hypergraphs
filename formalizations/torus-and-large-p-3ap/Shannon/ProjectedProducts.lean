module

public import Shannon.Grouping

@[expose] public section

/-! # The product bounds for projected capacity -/

noncomputable section
namespace Shannon.projected
open MeasureTheory Set

variable {G H : Type} [MeasureSpace G] [MeasureSpace H]
  [IsProbabilityMeasure (volume : Measure G)] [IsProbabilityMeasure (volume : Measure H)]
  [AddCommGroup G] [AddCommGroup H] {A : Set G} {B : Set H} {v w : ℝ}

omit [IsProbabilityMeasure (volume : Measure G)] in
private lemma multiply (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ r ∈ rates A, r*v ≤ w) : projected A*v ≤ w := by
  rcases hv.eq_or_lt with rfl|hv
  · rwa [mul_zero]
  exact (le_div_iff₀ hv).mp (upper fun _ hr => (le_div_iff₀ hv).mpr (h _ hr))

theorem prod_lower (hg : Uniform G) (hh : Uniform H) (A : Set G) (B : Set H) :
    projected A * projected B ≤ projected (A ×ˢ B) := by
  apply multiply (nonneg _) (nonneg _)
  rintro r ⟨hr,n,hn,h⟩
  rw [mul_comm]
  apply multiply hr (nonneg _)
  rintro s ⟨hs,m,hm,k⟩
  have h₁ := repeat_length hr h m
  have h₂ := repeat_length hs k n
  rw [mul_comm n m] at h₂
  apply lower (Nat.mul_pos hm hn) (mul_nonneg hs hr)
  rw [mul_comm s r,mul_pow]
  apply (h₁.prod h₂ (hg.pi _) (hh.pi _) (by positivity) (by positivity)).pull _
    (volume_measurePreserving_arrowProdEquivProdArrow G H _) (fun _ _ => rfl)
  exact fun x hx => mem_boxPower.mpr fun i =>
    ⟨mem_boxPower.mp hx.1 i,mem_boxPower.mp hx.2 i⟩

private lemma fiber_bound {n : ℕ} (hn : 0 < n) (hg : Uniform G) (ha : MeasurableSet A)
    (h : Projects (boxPower n A ×ˢ boxPower n B) v) :
    v ≤ volume.real A ^ n * projected B ^ n := by
  obtain ⟨M,L,hM,hL,K,hK,hk,⟨f,hf,hp⟩,hv⟩ := h
  let T := (fun x : Fin n → G => M • x) ⁻¹' boxPower n A
  have hm := hg.pi n M hM
  have ht : MeasurableSet T := (boxPower_meas ha n).preimage hm.measurable
  have he (x) : volume.real (Prod.mk x ⁻¹' K) ≤ T.indicator (fun _ => projected B ^ n) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      apply bound hn measureReal_nonneg
      have h' : Measurable (Prod.mk x : (Fin n → H) → _) := measurable_const.prodMk measurable_id
      refine ⟨M,L,hM,hL,_,hK.preimage h',fun y hy => (hk _ hy).2,
        ⟨f ∘ Prod.mk x,hf.comp h',?_⟩,le_rfl⟩
      intro y hy z hz t ht e
      obtain ⟨h₁,h₂⟩ := hp _ hy _ hz _ ht (Prod.ext rfl e)
      exact ⟨h₁,fun he => congrArg Prod.snd (h₂ he)⟩
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' K = ∅ := eq_empty_of_forall_notMem (fun _ hy => hx (hk _ hy).1)
      simp [this]
  have hi : Integrable (K.indicator (1 : (Fin n → G) × (Fin n → H) → ℝ))
      (volume.prod volume) := (integrable_const _).indicator hK
  have hj : Integrable (fun x => volume.real (Prod.mk x ⁻¹' K)) := by
    convert hi.integral_prod_left using 1
    ext x
    exact (integral_indicator_one (hK.preimage (measurable_const.prodMk measurable_id))).symm
  have h₁ := integral_mono hj ((integrable_const _).indicator ht) he
  have hv' : volume.real T = volume.real A ^ n :=
    (hm.measureReal_preimage (boxPower_meas ha n).nullMeasurableSet).trans (pi_volume A n)
  rw [← Alphabet.sections hK,integral_indicator_const _ ht,smul_eq_mul,hv'] at h₁
  exact hv.trans h₁

private lemma split_product {n : ℕ} (h : Projects (boxPower n (A ×ˢ B)) v) :
    Projects (boxPower n A ×ˢ boxPower n B) v := by
  apply h.pull _ ((volume_measurePreserving_arrowProdEquivProdArrow G H _).symm _)
    (fun _ _ => rfl)
  exact fun x hx => ⟨mem_boxPower.mpr (fun i => (mem_boxPower.mp hx i).1),
    mem_boxPower.mpr (fun i => (mem_boxPower.mp hx i).2)⟩

theorem prod_upper (hg : Uniform G) (ha : MeasurableSet A) (B : Set H) :
    projected (A ×ˢ B) ≤ volume.real A * projected B := by
  apply upper
  rintro r ⟨_,n,hn,h⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg measureReal_nonneg (nonneg _))
  rw [mul_pow]
  apply fiber_bound hn hg ha
  exact split_product h

theorem prod_upper' (hh : Uniform H) (hb : MeasurableSet B) (A : Set G) :
    projected (A ×ˢ B) ≤ projected A * volume.real B := by
  apply upper
  rintro r ⟨_,n,hn,h⟩
  rw [mul_comm]
  apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg measureReal_nonneg (nonneg _))
  rw [mul_pow]
  apply fiber_bound hn hh hb
  refine Projects.pull (A := boxPower n B ×ˢ boxPower n A) (B := boxPower n A ×ˢ boxPower n B)
    ?_ MeasurableEquiv.prodComm
    Measure.measurePreserving_swap (fun _ _ => rfl) (fun _ hx => ⟨hx.2,hx.1⟩)
  exact split_product h

end Shannon.projected
end
