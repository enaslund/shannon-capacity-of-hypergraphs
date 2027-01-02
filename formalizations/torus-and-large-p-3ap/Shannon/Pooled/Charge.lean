module

public import Shannon.Pooled.Windows

@[expose] public section

namespace Shannon.Probe.Pooled.Rule
noncomputable section
open Set MeasureTheory Tests Alphabet Jet intervalIntegral

variable (R : Rule)

lemma complement (F : Jet ℝ) (a s : ℝ) :
    R.window true (flat a - F) 0 s = a - R.window true F 0 s := by
  have hh := R.hh
  have hw := R.wp
  simp [window,c,l,r,flat]
  field_simp
  ring

lemma nonpos {F : Jet ℝ} (hf : ∀ n, ∀ x < 0, F n x = 0) (b n) {x} (hx : x < 0) :
    R.window b F n x = 0 := by
  have hl : 0 ≤ R.l := mul_nonneg R.hh.le (sub_nonneg.mpr
    ((div_le_one R.wp).mpr R.hw))
  simp only [window,hf n x hx,hf _ _ hx,hf _ _ (show x-R.h < 0 by linarith [R.hh]),
    hf _ _ (show x-R.l < 0 by linarith)]
  simp

variable [regime : Policy] {V : Prices} (P : Probe V) {a : ℝ} {F : Jet ℝ}

lemma charge_le (hs : R.e ≤ 0.4) (b) (s : ℝ) (ha : 0 ≤ a)
    (hf : Valid F) (hl : ∀ t, F 0 t ≤ a * P.earn b t) :
    R.window b F 0 s ≤ a*(2*V.val (interval R.e)*(P.read R.score R.he hs).earn b s) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.read_earn R.score R.he hs b s) ha)
  let f := fun y => a * P.charge R.score R.e b s y
  have hi (x y) : IntervalIntegrable f volume x y := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff,uIoc]
    refine Integrable.of_bound (P.charge_meas _ _ _ _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    unfold charge; split
    · rw [Real.norm_of_nonneg (P.bounds _ _).1]; exact (P.bounds _ _).2
    simp
  have he := R.he
  have hn (x y : ℝ) (h : x ≤ y) : 0 ≤ ∫ t in x..y, f t := by
    apply integral_nonneg h
    intro t _
    unfold f charge
    split
    · exact mul_nonneg ha (P.bounds _ _).1
    simp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_of_le (by linarith : -R.e ≤ 1),
    ← intervalIntegral.integral_const_mul, ← integral_add_adjacent_intervals
      (hi (-R.e) 0) (hi _ _)]
  cases b
  · apply le_add_of_nonneg_of_le (hn _ _ (by linarith))
    obtain ⟨h,w⟩ := R.full hf s 0 (he.le.trans R.cap)
    simp only [window,c,Bool.false_eq_true,ite_false,add_zero,zero_add]
    rw [← w]
    apply integral_mono_on_of_le_Ioo zero_le_one h (hi _ _)
    intro t ht
    simpa [f,charge,remain,legal,v,ht.1,ht.2] using hl (s-R.score.f t)
  obtain ⟨h,w⟩ := R.full hf s R.e R.cap
  have hk : (∫ y in R.e..1, F 0 (s-R.score.f y)) ≤ ∫ t in R.e..1, f t := by
    apply integral_mono_on_of_le_Ioo (by linarith) h (hi _ _)
    intro t ht
    have ho : legal R.e true t := .inr ht
    simpa [f,charge,remain,ho,v,show ¬t < 0 by linarith [ht.1]] using hl (s-R.score.f t)
  have h₀ : 1-R.r ≤ 1-R.e := by linarith [R.le_r]
  have h₁ : 1-R.e ≤ 1 := by linarith
  have hy : (∫ y in 1-R.e..1, F 0 (s-R.score.f y)) ≤ ∫ t in -R.e..0, f t := by
    have hz := integral_comp_add_right (a := -R.e) (b := 0) (fun t => F 0 (s-R.score.f t)) 1
    rw [zero_add, show -R.e+1 = 1-R.e by ring] at hz
    rw [← hz]
    apply integral_mono_on_of_le_Ioo (by linarith) _ (hi _ _)
    · intro t ht
      have ho : legal R.e true t := .inl ht
      simpa [f,charge,remain,ho,v,ht.2] using hl (s-R.score.f (t+1))
    have ht := (R.tail hf s (1-R.e) h₀ h₁).comp_add_right 1
    rwa [show 1-R.e-1 = -R.e by ring,sub_self] at ht
  rw [R.right hf s _ h₀ h₁, sub_sub_cancel,
    show R.h*(1-R.e/R.r) = R.l by
      rw [l,r,show R.e/(R.w*R.e)=1/R.w by field_simp [R.wp.ne', he.ne']]] at hy
  rw [w] at hk
  rw [← integral_add_adjacent_intervals (hi 0 R.e) (hi _ _)]
  simp only [window,c,ite_true,zero_add]
  linarith only [hy,hk,hn _ _ he.le]

end
end Shannon.Probe.Pooled.Rule
