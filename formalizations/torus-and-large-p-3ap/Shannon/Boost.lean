module

public import Shannon.Claims

@[expose] public section

/-!
# Amplifying a positive initial estimate

The restrictions move monotonically when the input approaches its
target from below. A strict margin in each row then improves a
uniformly positive fraction of all prices to the full claim.
-/

namespace Shannon.Row.Bid
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable {p : Law} {B : Bid p} [regime : Policy] {V : Prices}
  {F H : Family} {a x l m : ℝ}

lemma Improvement.full (h : B.Improvement V F a) (hm : Monotone F) (ha : 0 ≤ a)
    (hx : -0.5 < x) : a*(B.request x+B.ε) ≤ cash V F x := by
  have hf : Continuous fun y => a*(B.main y+B.extra x+B.ε) :=
    continuous_const.mul ((B.mc.add continuous_const).add continuous_const)
  apply le_of_tendsto (hf.continuousWithinAt (s := Iio x) (x := x))
  filter_upwards [B.persists x,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y h₁ h₂ h₃
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right h₁ _) _) ha)
    ((h.ordinary _ h₃).trans (before V hm h₂))

lemma Improvement.cut (h : B.Improvement V F a) (hm : Monotone F) (ha : 0 ≤ a)
    (hx : p.short x) (hl : l ∈ Ico 0 (p.allowance x)) :
    a*(B.cost x l+B.ε) ≤ p.price V F x (p.L x-l) := by
  have hf : Continuous fun y => a*(B.main y+B.extra x-B.debit y l+B.ε) :=
    continuous_const.mul (((B.mc.add continuous_const).sub
      (B.cont_debit continuous_id continuous_const)).add continuous_const)
  apply le_of_tendsto (hf.continuousWithinAt (s := Iio x) (x := x))
  filter_upwards [B.persists x,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1),
    mem_nhdsWithin_of_mem_nhds (p.cont_allowance.continuousAt.eventually
      (lt_mem_nhds hl.2))] with y h₁ h₂ h₃ h₄
  have hxy : y < x := h₂
  have hu := h.limited y ⟨h₃,(p.L_mono hxy.le).trans hx.2⟩ l ⟨hl.1,h₄⟩
  apply le_trans _ (hu.trans _)
  · unfold cost request; gcongr
  apply budget.mono V isOpen_interior (p.cut_open F x _)
  intro u hy
  refine ⟨room_of_lt hm hxy ((interior_mono inter_subset_left) hy),?_⟩
  rw [← p.below_width]
  exact p.below_mono hxy.le (add_le_add_left (p.A_anti hxy.le) l) (interior_subset hy).2

structure Bounded (B : Bid p) (m : ℝ) : Prop where
  pos : 0 < m
  top : ∀ x, -0.5 < x → B.request x ≤ m
  low : ∀ x, p.short x → ∀ l ∈ Ico 0 (p.allowance x), B.cost x l ≤ m

lemma Improvement.next (h : B.Improvement V F a) (hm : Monotone F) (ha : 0 ≤ a)
    (hb : B.Bounded m) : B.Backed V F (a*(1+B.ε/m)) := by
  have he {u : ℝ} (hu : u ≤ m) : a*(1+B.ε/m)*u ≤ a*(u+B.ε) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    have hl := mul_le_mul_of_nonneg_left hu (div_nonneg B.ep.le hb.pos.le)
    rw [div_mul_cancel₀ _ hb.pos.ne'] at hl
    linarith only [hl]
  exact ⟨fun x hx => (he (hb.top _ hx)).trans (h.full hm ha hx),
    fun x hx l hl => (he (hb.low x hx _ hl)).trans (h.cut hm ha hx hl)⟩

lemma Backed.weaken (h : B.Backed V F a) (hb : 1 ≤ a) : B.Backed V F 1 := by
  refine ⟨fun x hx => le_trans (mul_le_mul_of_nonneg_right hb (B.req_pos _)) (h.ordinary _ hx),?_⟩
  intro x hx l hl
  rcases le_total 0 (B.cost x l) with hc|hc
  · exact (mul_le_mul_of_nonneg_right hb hc).trans (h.limited x hx _ hl)
  rw [one_mul]
  exact hc.trans (budget.bounds V (p.cut_open F x _)).1

theorem amplify (hm : Monotone F) (hb : B.Bounded m) (ha : 0 < a)
    (h : B.Backed V F a)
    (hi : ∀ t ∈ Ioc (0:ℝ) 1, B.Backed V F t → B.Improvement V F t) :
    ∀ x, -0.5 < x → B.request x+B.ε ≤ cash V F x := by
  have hu : B.Backed V F 1 := by
    let r := 1+B.ε/m
    have hr : 1 < r := lt_add_of_pos_right _ (div_pos B.ep hb.pos)
    have hr' := zero_lt_one.trans hr
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/a) hr
    have hl : 1 ≤ a*r^n := by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hn).le
    suffices B.Backed V F 1 ∨ B.Backed V F (a*r^n) from this.elim id (·.weaken hl)
    clear hn hl
    induction n with
    | zero => right; simpa
    | succ n ih =>
      rcases ih with g|g
      · exact .inl g
      rcases le_total 1 (a*r^n) with k|k
      · exact .inl (g.weaken k)
      rw [pow_succ,← mul_assoc]
      exact .inr ((hi _ ⟨by positivity,k⟩ g).next hm (by positivity) hb)
  intro x hx
  simpa using (hi 1 ⟨zero_lt_one,le_rfl⟩ hu).full hm zero_le_one hx

end
end Shannon.Row.Bid
