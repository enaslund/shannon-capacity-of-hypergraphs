module

public import Shannon.Charge

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral
open scoped Classical

lemma angle_rep (a : ℝ) (x : UnitAddCircle) : angle (rep a x) = x := by
  unfold rep
  rw [map_add,angle_apply (2 * _),mul_div_cancel_left₀ _ (by norm_num),coe_frac,add_sub_cancel]

namespace Probe
variable [regime : Policy] {V : Prices} (P : Probe V) {e : ℝ}

def start (e k c : ℝ) : Set (ℝ × P.base) :=
  {x | x.1 ∈ Ioo 0 (2*e) ∧ (k*(x.1/e)+c,x.2) ∈ P.sets false} ∪
  Ioo (2*e) 1 ×ˢ P.base.support ∪
  {x | x.1 ∈ Ioo 1 (1+e) ∧ (k*((x.1-1)/e)+c,x.2) ∈ P.sets true}

lemma start_open (e k c) : IsOpen (P.start e k c) := by
  apply IsOpen.union
  · apply IsOpen.union
    · exact (isOpen_Ioo.preimage continuous_fst).inter ((P.opens false).preimage
        (show Continuous (fun x : ℝ × P.base => (k*(x.1/e)+c,x.2)) by fun_prop))
    exact isOpen_Ioo.prod P.op
  exact (isOpen_Ioo.preimage continuous_fst).inter ((P.opens true).preimage
    (show Continuous (fun x : ℝ × P.base => (k*((x.1-1)/e)+c,x.2)) by fun_prop))

lemma start_range (he : 0 < e) (hs : e ≤ 1/2) {k c : ℝ} {x : ℝ × P.base}
    (hx : x ∈ P.start e k c) : x.1 ∈ Ioo 0 (1+e) ∧ x.2 ∈ P.base.support := by
  rcases hx with (⟨⟨a,b⟩,h⟩|⟨⟨a,b⟩,h⟩)|⟨⟨a,b⟩,h⟩
  · exact ⟨⟨a,by linarith⟩,P.sub false (k*(x.1/e)+c,x.2) h⟩
  · exact ⟨⟨by linarith,by linarith⟩,h⟩
  exact ⟨⟨by linarith,b⟩,P.sub true (k*((x.1-1)/e)+c,x.2) h⟩

lemma start_le (he : 0 < e) (hs : e ≤ 1/2) {k c : ℝ} {r s t : ℝ} {x y z : P.base}
    (hx : (r,x) ∈ P.start e k c) (hy : (s,y) ∈ P.start e k c) (hz : (t,z) ∈ P.start e k c)
    (ha : angle r + angle t = angle s + angle s) (hb : x+z = y+y) : 2*s ≤ r+t := by
  have h (u : ℝ) (a : P.base) (hu : (u,a) ∈ P.start e k c) :
      0 < u ∧ u < 1+e := (P.start_range he hs hu).1
  obtain ⟨r₀,r₁⟩ := h _ _ hx
  obtain ⟨s₀,s₁⟩ := h _ _ hy
  obtain ⟨t₀,t₁⟩ := h _ _ hz
  by_contra! hh
  have eq := angle_wrap (x := s+s-(r+t)) (by linarith) (by linarith)
    (by rw [map_sub,map_add,map_add,ha,sub_self])
  have ep (u : ℝ) (a : P.base) (hu : (u,a) ∈ P.start e k c) (h : u < 2*e) :
      (k*(u/e)+c,a) ∈ P.sets false := by
    rcases hu with (⟨_,h⟩|⟨⟨h',_⟩,_⟩)|⟨⟨h',_⟩,_⟩
    · exact h
    · exact (not_lt.mpr h'.le h).elim
    exact (not_lt.mpr (show 2*e ≤ 1 by linarith) (h'.trans h)).elim
  have mp : (k*((s-1)/e)+c,y) ∈ P.sets true := by
    rcases hy with (⟨⟨_,h⟩,_⟩|⟨⟨_,h⟩,_⟩)|⟨_,h⟩
    · change s < 2*e at h; linarith
    · change s < 1 at h; linarith
    exact h
  apply P.mixed _ (ep _ _ hx (by linarith)) mp (ep _ _ hz (by linarith)) hb
  apply le_of_eq
  linear_combination (-k/e) * eq

def payoff (e k c t : ℝ) :=
  (Ioo 0 (2*e)).indicator (fun x => P.earn false (k*(x/e)+c)) t +
  (Ioo (2*e) 1).indicator (fun _ => (1:ℝ)) t +
  (Ioo 1 (1+e)).indicator (fun x => P.earn true (k*((x-1)/e)+c)) t

lemma payoff_bound (hs : e ≤ 1/2) (k c t : ℝ) :
    V.val P.base * P.payoff e k c t ≤ V.pay P.base (Prod.mk t ⁻¹' P.start e k c) := by
  unfold payoff
  have hm := ((P.start_open e k c).preimage
    ((continuous_const (y := t)).prodMk continuous_id)).measurableSet
  by_cases ht : t ∈ Ioo 0 (2*e)
  · rw [indicator_of_mem ht,indicator_of_notMem (show t ∉ Ioo (2*e) 1 from
        fun h => h.1.not_ge ht.2.le),indicator_of_notMem (show t ∉ Ioo 1 (1+e) from
        fun h => by linarith [ht.2,h.1]),add_zero,add_zero,earn,mul_div_cancel₀ _ P.pos.ne']
    exact V.pay_mono (P.part_open _ _).measurableSet hm fun _ hx => Or.inl (.inl ⟨ht,hx⟩)
  rw [indicator_of_notMem ht,zero_add]
  by_cases ha : t ∈ Ioo (2*e) 1
  · rw [indicator_of_mem ha,indicator_of_notMem (show t ∉ Ioo 1 (1+e) from
      fun h => h.1.not_ge ha.2.le),add_zero,mul_one]
    exact (V.pay_full P.base).ge.trans (V.pay_mono P.base.measurable hm
      fun _ hx => Or.inl (.inr ⟨ha,hx⟩))
  rw [indicator_of_notMem ha,zero_add]
  by_cases hb : t ∈ Ioo 1 (1+e)
  · rw [indicator_of_mem hb,earn,mul_div_cancel₀ _ P.pos.ne']
    exact V.pay_mono (P.part_open _ _).measurableSet hm fun _ hx => Or.inr ⟨hb,hx⟩
  rw [indicator_of_notMem hb,mul_zero]
  exact V.pay_nonneg _ _

lemma payoff_meas (e k c : ℝ) : Measurable (P.payoff e k c) :=
  ((Measurable.indicator (by fun_prop) measurableSet_Ioo).add
    (measurable_const.indicator measurableSet_Ioo)).add
    (Measurable.indicator (by fun_prop) measurableSet_Ioo)

lemma payoff_int (e k c : ℝ) {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => P.payoff e k c (f x)) μ := by
  simp only [payoff,← indicator_comp_right]
  exact (((P.integ false (by fun_prop)).indicator (measurableSet_Ioo.preimage hf)).add
    ((integrable_const _).indicator (measurableSet_Ioo.preimage hf))).add
    ((P.integ true (by fun_prop)).indicator (measurableSet_Ioo.preimage hf))

lemma loc (e k c) : Mesh.LocalInt (P.payoff e k c) := by
  intro a b
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
    rw [isFiniteMeasure_restrict]
    exact (measure_Ioc_lt_top (μ := volume) (a := min a b) (b := max a b)).ne
  exact intervalIntegrable_iff.mpr (P.payoff_int e k c measurable_id)

lemma start_bound (he : 0 < e) (hs : e ≤ 1/2) (k c : ℝ) :
    (∫ x in (0:ℝ)..1+e, P.payoff e k c x) ≤ 2 * V.val (interval e) := by
  let g (x : UnitAddCircle) := rep (-e) x + e
  have hg : Measurable g := (rep_meas _).add_const _
  let T := P.start e k c
  let K := (Prod.map g id) ⁻¹' T
  have hm : MeasurableSet K := (P.start_open _ _ _).measurableSet.preimage
    (hg.prodMap measurable_id)
  have h1 (x : UnitAddCircle) : angle (g x) = x + angle e := by
    unfold g; rw [map_add,angle_rep]
  have hr : Staged (inside K) fun x y z =>
      (2^0 : ℕ) • x.1 = (2^0 : ℕ) • y.1 ∧ g x.1 = g y.1 ∧ g x.1 = g z.1 := by
    have hh : ∀ x y z, inside K x y z → 2*g y.1 ≤ g x.1 + g z.1 := by
      rintro x y z ⟨hx,hy,hz,eq⟩
      apply P.start_le he hs (k := k) (c := c) (x := x.2) (y := y.2) (z := z.2) hx hy hz _
        (congrArg Prod.snd eq)
      rw [h1,h1,h1,add_add_add_comm,add_add_add_comm y.1,show x.1+z.1=y.1+y.1 from
        congrArg Prod.fst eq]
    apply (Staged.measure (g ∘ Prod.fst) (hg.comp measurable_fst) hh).mono
    rintro x y z ⟨_,h,h'⟩
    have hx := congrArg angle (show g x.1 = g y.1 from h)
    rw [h1,h1] at hx
    exact ⟨congrArg _ (add_right_cancel hx),h,h.trans h'⟩
  have hi := (P.payoff_int e k c (μ := volume) hg).const_mul (V.val P.base)
  have h := V.integrate (A := interval e) (B := P.base) hg hm hr (P.start_open e k c)
    (fun _ _ => id) (f := fun t => V.val P.base * P.payoff e k c t)
    (measurable_const.mul (P.payoff_meas e k c)) hi (P.payoff_bound hs k c)
  have hK : K ⊆ (interval e ⊗ₐ P.base).support := by
    intro x hx
    obtain ⟨⟨a,b⟩,h⟩ := P.start_range he hs (x := (g x.1,x.2)) (k := k) (c := c) hx
    change 0 < g x.1 at a
    change g x.1 < 1+e at b
    exact ⟨by rw [interval_support]; exact ⟨g x.1 - e,⟨by linarith,by linarith⟩,
      by rw [map_sub,h1,add_sub_cancel_right]⟩,h⟩
  replace h := h.trans ((V.pay_mono hm (interval e ⊗ₐ P.base).measurable hK).trans_eq
    (V.pay_full _))
  rw [V.prod,MeasureTheory.integral_const_mul,angle_integral (-e), integral_congr_Ioo_of_le
      (g := fun r => P.payoff e k c (r+e)) (by linarith)
      (fun r hr => by simp [g,rep_angle hr]),integral_comp_add_right,
      show -e+2+e=2 by ring, neg_add_cancel] at h
  have htail : (∫ x in 1+e..2, P.payoff e k c x) = 0 := by
    rw [integral_congr_Ioo_of_le (g := fun _ => 0) (by linarith) ?_,intervalIntegral.integral_zero]
    intro x hx
    simp [payoff,indicator,show ¬x<2*e by linarith [hx.1],show ¬x<1 by linarith [hx.1],
      show ¬x<1+e by linarith [hx.1]]
  have hint := P.loc e k c
  rw [← integral_add_adjacent_intervals (hint 0 (1+e)) (hint _ 2),htail,add_zero] at h
  apply le_of_mul_le_mul_left _ P.pos
  linarith

def J (k c : ℝ) (f : Bool → ℝ → ℝ) :=
  (∫ x in (0:ℝ)..2, f false (k*x+c)) + (∫ x in (0:ℝ)..1, f true (k*x+c))

lemma payoff_exact (he : 0 < e) (hs : e ≤ 1/2) (k c : ℝ) :
    (∫ x in (0:ℝ)..1+e, P.payoff e k c x) = 1 + e * (J k c P.earn - 2) := by
  have hi := P.loc e k c
  rw [← integral_add_adjacent_intervals (hi 0 (2*e)) (hi _ _),
    ← integral_add_adjacent_intervals (hi (2*e) 1) (hi _ _)]
  have h₁ : (∫ x in (0:ℝ)..2*e, P.payoff e k c x) =
      e * ∫ x in (0:ℝ)..2, P.earn false (k*x+c) := by
    rw [integral_congr_Ioo_of_le (g := fun t => P.earn false (k*(t/e)+c)) (by positivity) ?_,
      integral_comp_div (fun t => P.earn false (k*t+c)) he.ne',zero_div,
      mul_div_cancel_right₀ _ he.ne',smul_eq_mul]
    intro x hx
    simp [payoff,indicator, hx.1,hx.2, not_lt.mpr hx.2.le,show ¬1<x by linarith [hx.2]]
  have h₂ : (∫ x in 2*e..1, P.payoff e k c x) = 1-2*e := by
    rw [integral_congr_Ioo_of_le (g := fun _ => 1) (by linarith) ?_,
      intervalIntegral.integral_const,smul_eq_mul,mul_one]
    intro x hx
    simp [payoff,indicator,hx.1,hx.2,not_lt.mpr hx.1.le,not_lt.mpr hx.2.le]
  have h₃ : (∫ x in (1:ℝ)..1+e, P.payoff e k c x) =
      e * ∫ x in (0:ℝ)..1, P.earn true (k*x+c) := by
    rw [integral_congr_Ioo_of_le (g := fun t => P.earn true (k*((t-1)/e)+c)) (by linarith) ?_,
      integral_comp_sub_right (fun t => P.earn true (k*(t/e)+c)),
      integral_comp_div (fun t => P.earn true (k*t+c)) he.ne',sub_self,zero_div,
      add_sub_cancel_left,div_self he.ne',smul_eq_mul]
    intro x hx
    simp [payoff,indicator,hx.1,hx.2,not_lt.mpr hx.1.le,show ¬x<2*e by linarith [hx.1]]
  unfold J
  rw [h₁,h₂,h₃]
  ring

/-- Interval recursion, including products and arbitrary affine initial budgets. -/
theorem quotient (he : 0 < e) (hs : e ≤ 1/2) (k c : ℝ) :
    1 + e * (J k c P.earn - 2) ≤ 2 * V.val (interval e) := by
  rw [← P.payoff_exact he hs]
  exact P.start_bound he hs k c

end Probe
end
end Shannon
