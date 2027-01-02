module

public import Shannon.Rebate

@[expose] public section

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Law intervalIntegral

namespace Rebate
variable {p : Law} {R : Rebate} {F : Spline} {c x l : ℝ} (v : R.Valid p F c)

lemma zero (R : Rebate) (p : Law) (F : Spline) (c x) : R.loss p F c x 0 = 0 := by
  simp [loss,area,credit,min_eq_left (show 0 ≤ R.stop p x from le_max_left _ _)]

lemma paid_on {f : ℝ → ℝ} (hf : Continuous f) {w}
    (hl : 0 ≤ l) (hw : R.stop p x ≤ w)
    (hp : ∀ r ∈ Ioo (p.A x) (p.A x+min l w), 0 ≤ f r)
    (hc : ∀ u ∈ Ioo 0 (R.stop p x), R.bill p x u ≤ f (p.A x+u)) :
    (∫ u in 0..min l (R.stop p x), R.bill p x u) ≤
      ∫ r in p.A x..p.A x+min l w, f r := by
  let b := min l (R.stop p x)
  have hb : 0 ≤ b := le_min hl (le_max_left _ _)
  have ht : b ≤ min l w := min_le_min le_rfl hw
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable _ (p.A x+b))
    (hf.intervalIntegrable _ _)]
  apply le_add_of_le_of_nonneg
  · have hu := integral_mono_on_of_le_Ioo (μ := volume) hb
      ((R.cont_bill p x).intervalIntegrable _ _)
      ((hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      (fun u h => hc u ⟨h.1,h.2.trans_le (min_le_right _ _)⟩)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,integral_comp_add_left,add_zero] using hu
  have hu := integral_mono_on_of_le_Ioo (μ := volume)
    (show p.A x+b ≤ p.A x+min l w by linarith) (intervalIntegrable_const (c := (0:ℝ)))
    (hf.intervalIntegrable _ _) (fun r h => hp r ⟨by linarith [h.1],h.2⟩)
  simpa using hu

include v

lemma nonnegative (hf : ∀ y, 0 ≤ F.val y) (hx : p.short x) (hl : 0 ≤ l) :
    0 ≤ R.loss p F c x l := by
  apply nonneg_of_mul_nonneg_right _ v.cp
  rw [R.cost p F c x l v.cp v.tilt,sub_nonneg]
  have ht : R.stop p x ≤ max l (R.stop p x) := le_max_right _ _
  simpa using paid_on F.continuous hl ht (fun _ _ => hf _) (v.small x hx)

variable {P : Pattern p}
omit v in
lemma refund (m : p.Clear) (h : R.Valid p P.f P.c)
    (e : P.loss = R.loss p P.f P.c) (hx : p.short x) (hl : 0 ≤ l) :
    P.removed x l ≤ P.c*P.loss x l := by
  rw [Pattern.removed,e,R.cost p P.f P.c x l P.cp h.tilt]
  apply sub_le_sub_left
  apply paid_on (P.tax_cont _) hl (h.range x hx).2
  · intro r hr
    have hv := m.next x hx r ⟨hr.1,hr.2.trans_le (by linarith [min_le_right l (3*p.d)])⟩
    rw [Pattern.tax,e]
    exact nonnegative h (fun y => (P.val y).1)
      ⟨(m.left x hx).trans_lt hr.1,hv.1⟩ (le_max_left _ _)
  intro u hu
  rw [Pattern.tax,e]
  exact h.claim x hx u hu

end Rebate
end
end Shannon.Row
