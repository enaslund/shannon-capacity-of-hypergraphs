module

public import Shannon.TwoArcs

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral Filter

namespace Stream
variable (G : Stream) {a b l r : ℝ}

lemma affine_int (a b l r : ℝ) (h : a ≠ 0) :
    IntervalIntegrable (fun x => G (a*x+b)) volume l r := by
  have h₁ := (G.int (a*l+b) (a*r+b)).comp_add_right b
  rw [add_sub_cancel_right,add_sub_cancel_right] at h₁
  have h₂ := h₁.comp_mul_left (c := a)
  rwa [mul_div_cancel_left₀ _ h,mul_div_cancel_left₀ _ h] at h₂

lemma substitute {f : ℝ → ℝ} (ha : 0 < a) (hl : l ≤ r)
    (hi : IntervalIntegrable f volume l r) (h : ∀ x ∈ Ioo l r, f x ≤ G (a*x+b)) :
    a*(∫ t in l..r, f t) ≤ G.pay (a*l+b) (a*r+b) := by
  have hh := integral_mono_on_of_le_Ioo hl hi (G.affine_int _ b _ _ ha.ne') h
  rw [integral_comp_mul_add G.cost ha.ne',smul_eq_mul,le_inv_mul_iff₀ ha] at hh
  exact hh

lemma subpay {s t : ℝ} (hl : l ≤ s) (hu : t ≤ r) : G.pay s t ≤ G.pay l r := by
  rw [← G.add l s r,← G.add s t r]
  exact le_add_of_nonneg_of_le (G.nonneg hl) (le_add_of_nonneg_right (G.nonneg hu))

end Stream

namespace Probe.Extension

variable (D : Extension) [regime : Policy] {V : Prices} (P : Probe V) (k c : ℝ)

def amount (t : ℝ) := V.pay P.base (Prod.mk t ⁻¹' D.W P k c)

lemma amount_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) : Integrable (D.amount P k c ∘ f) μ :=
  integrable_of_le_of_le ((V.slice_meas (D.op P k c)).comp hf).aestronglyMeasurable
    (Eventually.of_forall fun _ => V.pay_nonneg _ _)
    (Eventually.of_forall fun x =>
      (V.bounds (P.base.cut (Prod.mk (f x) ⁻¹' D.W P k c))).2.trans measureReal_le_one)
    (integrable_const 0) (integrable_const 1)

def flow : Stream where
  cost := D.amount P k c
  pos _ := V.pay_nonneg _ _
  int _ _ := ⟨D.amount_int P k c measurable_id,D.amount_int P k c measurable_id⟩

lemma lower {j} (hj : j = 0 ∨ j = 1) :
    (D.U-D.left j + D.e*(J k c P.earn-2)) * V.val P.base / 2 ≤
      (D.flow P k c).pay j (j+1) := by
  let a := (D.U-D.left j)/2
  let b := D.left j/2+j
  let f := D.e/(D.U-D.left j)
  have hw : 0 < D.U-D.left j := by linarith [(D.widths hj).2,D.he]
  have ha : 0 < a := half_pos hw
  have hf : 0 < f := div_pos D.he hw
  have hs : f ≤ 1/2 := (div_le_iff₀ hw).mpr (by linarith [(D.widths hj).2])
  have h (t : ℝ) (_ : t ∈ Ioo 0 (1+f)) :
      V.val P.base * P.payoff f k c t ≤ (D.flow P k c) (a*t+b) := by
    apply (P.payoff_bound hs k c t).trans
    apply V.pay_mono ((P.start_open _ _ _).preimage (continuous_const.prodMk continuous_id)).measurableSet
      ((D.op P k c).preimage (continuous_const.prodMk continuous_id)).measurableSet
    intro x hx
    have hh : (a*t+b,x) ∈ D.layer P k c j := by
      change ((2*(a*t+b-j)-D.left j)/(D.U-D.left j),x) ∈ P.start f k c
      rw [show (2*(a*t+b-j)-D.left j)/(D.U-D.left j)=t by
        unfold a b; field_simp; ring]
      exact hx
    rcases hj with rfl|rfl
    · exact .inl hh
    exact .inr hh
  have hi := (D.flow P k c).substitute ha (by linarith : 0 ≤ 1+f)
    ((P.loc f k c _ _).const_mul _) h
  rw [intervalIntegral.integral_const_mul,P.payoff_exact hf hs] at hi
  have he : a*(1+f)+b = j+(D.U+D.e)/2 := by
    unfold a b f
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (hi.trans ((D.flow P k c).subpay (by
    unfold b; linarith [(D.widths hj).1]) (by linarith [D.length])))
  unfold a f
  field_simp

theorem quotient (ok : regime.split) :
    1+D.e*(J k c P.earn-2) ≤ 2 * V.pay full (arcs D.l (D.U+D.e) (D.U+D.e)) := by
  have hm : MeasurableSet (D.K P k c) :=
    (D.op P k c).measurableSet.preimage ((rep_meas 0).prodMap measurable_id)
  have h := V.integrateTests (A := full) (B := P.base) (rep_meas 0) hm (rank ok)
    (D.op P k c) (fun _ _ => id) (V.slice_meas (D.op P k c))
    (D.amount_int P k c (rep_meas 0)) (fun _ => le_rfl)
  replace h := h.trans (V.pay_mono hm ((arcs_open _ _ _).prod P.op).measurableSet sub)
  rw [V.pay_prod (arcs_open _ _ _).measurableSet P.op.measurableSet,V.pay_full,angle_integral 0,
      integral_congr_Ioo_of_le (g := D.amount P k c) (by norm_num)
        (fun x hx => by rw [rep_angle hx]; rfl),zero_add] at h
  have h₁ := D.lower P k c (.inl rfl)
  have h₂ := D.lower P k c (.inr rfl)
  norm_num [left] at h₁ h₂
  change (D.flow P k c).pay 0 2 / 2 ≤ _ at h
  rw [← (D.flow P k c).add 0 1 2] at h
  apply le_of_mul_le_mul_right _ P.pos
  linarith [congrArg (· * V.val P.base) D.total]

end Probe.Extension
end
end Shannon
