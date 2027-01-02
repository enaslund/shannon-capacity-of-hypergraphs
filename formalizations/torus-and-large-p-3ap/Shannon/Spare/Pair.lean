module

public import Shannon.Spare.Stripes

@[expose] public section

namespace Shannon.Probe.Mask.Stripe
open Set MeasureTheory Alphabet
noncomputable section

variable (D : Extension)

lemma width : 2*D.e ≤ 1 := by linarith [D.hl,D.short]
lemma limit : D.l+2*D.e ≤ D.U := by unfold Extension.U; linarith [D.short]
lemma cap : D.l+2*D.e ≤ 2 := by linarith [limit D,D.length,D.he]

def first : Tag full where
  U := strip 0 (0+2*D.e) 1
  hm := measurable ..
  budget x := (read x-0)/D.e
  hb := (read_meas.sub_const _).div_const _
  free _ := false
  hf := by simp
  p := 1
  reads := by
    apply (ordered (l := 0) (u := 0+2*D.e) (by linarith [width D]) (fun _ h =>
      (at_strip le_rfl (by linarith [width D]) (.inr rfl) h).1)).mono
    exact fun _ _ _ h => ⟨h.1,by rw [h.2.1],by rw [h.2.2]⟩

open scoped Classical in
def second : Tag full where
  U := strip D.l (D.l+2*D.e) 0 ∪ strip D.l (D.l+2*D.e) 1
  hm := (measurable ..).union (measurable ..)
  budget x := (read x-D.l)/D.e
  hb := (read_meas.sub_const _).div_const _
  free x := decide (x ∈ strip D.l (D.l+2*D.e) 1)
  hf := by simpa using measurable D.l (D.l+2*D.e) 1
  p := 1
  reads := by
    apply (ordered (l := D.l) (u := D.l+2*D.e) (by linarith [width D]) (fun _ h =>
      h.elim (fun h => (at_strip D.hl (cap D) (.inl rfl) h).1)
        (fun h => (at_strip D.hl (cap D) (.inr rfl) h).1))).mono
    exact fun _ _ _ h => ⟨h.1,by rw [h.2.1],by rw [h.2.2]⟩

lemma strict {x} (h : x ∈ strip D.l (D.l+2*D.e) 0) : (second D).free x = false := by
  have hh := disjoint_left.mp (disjoint D.hl (cap D)) h
  simp [second,hh]

lemma backup {x} (h : x ∈ strip D.l (D.l+2*D.e) 1) : (second D).free x = true := by
  simp [second,h]

lemma first_integral (F : Bool → Jet ℝ) :
    (first D).integral F = D.e/4 * ∫ t in (0:ℝ)..2, F false 0 t :=
  payment D.he (by norm_num) le_rfl (by linarith [width D]) (.inr rfl)
    (fun x => F false 0 ((read x-0)/D.e)) (F false 0) (fun _ _ => rfl)

lemma second_integral (e : ℝ) {L : List (Step ℝ)} (h : ∀ S ∈ L, Step.Good S) (w) :
    (second D).integral (Probe.endpoint e L w) =
      D.e/4 * (∫ t in (0:ℝ)..2, Probe.endpoint e L w false 0 t) +
      D.e/4 * (∫ t in (0:ℝ)..2, Probe.endpoint e L w true 0 t) := by
  have hi := (second D).integrable e w h
  let F (x : UnitAddCircle) := Probe.endpoint e L w ((second D).free x) 0 ((read x-D.l)/D.e)
  change Integrable F at hi
  change (∫ x in strip D.l (D.l+2*D.e) 0 ∪ strip D.l (D.l+2*D.e) 1, F x) = _
  rw [setIntegral_union (disjoint D.hl (cap D)) (measurable ..)
    hi.integrableOn hi.integrableOn]
  exact congrArg₂ (· + ·)
    (payment D.he (by norm_num) D.hl (cap D) (.inl rfl) F _ (by
      intro x hx
      unfold F
      rw [strict D hx]))
    (payment D.he (by norm_num) D.hl (cap D) (.inr rfl) F _ (by
      intro x hx
      unfold F
      rw [backup D hx]))

variable [regime : Policy] {V : Prices} (P : Probe V)

def center : Set (UnitAddCircle × P.base) :=
  {x | read x.1 ∈ Ioo D.U (D.U+D.e) ∧ ((read x.1-D.U)/D.e,x.2) ∈ P.sets true}

def mid : Set (ℝ × P.base) :=
  {x | x.1 ∈ Ioo D.U (D.U+D.e) ∧ ((x.1-D.U)/D.e,x.2) ∈ P.sets true}

lemma mid_open : IsOpen (mid D P) :=
  (isOpen_Ioo.preimage continuous_fst).inter ((P.opens true).preimage
    (show Continuous (fun x : ℝ × P.base => ((x.1-D.U)/D.e,x.2)) by fun_prop))

lemma center_meas : MeasurableSet (center D P) :=
  (mid_open D P).measurableSet.preimage ((read_meas.comp measurable_fst).prodMk measurable_snd)

lemma center_order : Staged (inside (center D P)) fun x y z =>
    (2^1:ℕ) • x.1 = (2^1:ℕ) • y.1 ∧ read x.1 = read y.1 ∧ read x.1 = read z.1 := by
  have h := ordered (U := read ⁻¹' Ioo D.U (D.U+D.e)) (by linarith [width D])
    (fun _ h => h)
  apply ((h.map measurable_fst).mono fun _ _ _ h => ⟨h.1,h.2.1,h.2.1.trans h.2.2⟩).weaken
  exact fun _ _ _ h => ⟨h.1.1,h.2.1.1,h.2.2.1.1,congrArg Prod.fst h.2.2.2⟩

theorem center_bound : D.e/2 * (∫ u in (0:ℝ)..1, P.earn true u) * V.val P.base ≤
    V.pay (full ⊗ₐ P.base) (center D P) := by
  let I := Ioo D.U (D.U+D.e)
  let f (u : ℝ) := P.earn true ((u-D.U)/D.e) * V.val P.base
  let g (x : UnitAddCircle) := f (read x)
  have hi : Integrable g := (P.integ true
    ((read_meas.sub_const D.U).div_const D.e)).mul_const _
  have hm : Measurable f := ((P.earn_meas _).comp
    ((measurable_id.sub_const D.U).div_const D.e)).mul_const _
  have h : ∫ x, I.indicator f (read x) ≤ V.pay (full ⊗ₐ P.base) (center D P) := by
    refine V.integrate (A := full) (B := P.base) read_meas (center_meas D P)
      (center_order D P) (mid_open D P) (fun _ _ => id)
      (hm.indicator measurableSet_Ioo) (hi.indicator (measurableSet_Ioo.preimage read_meas)) ?_
    intro y
    by_cases hy : y ∈ I
    · have e : Prod.mk y ⁻¹' mid D P = P.part true ((y-D.U)/D.e) := by
        ext z
        exact ⟨fun a => a.2,fun a => ⟨hy,a⟩⟩
      rw [indicator_of_mem hy,e]
      unfold f earn
      rw [div_mul_cancel₀ _ P.pos.ne']
    rw [indicator_of_notMem hy]
    exact V.pay_nonneg ..
  have hl : 0 ≤ D.U := by unfold Extension.U; linarith [D.hl]
  have hu := D.length.le
  have heq : read ⁻¹' I = strip D.U (D.U+D.e) 0 ∪ strip D.U (D.U+D.e) 1 := by
    ext x
    exact ⟨fun h => find h hl hu,fun h => h.elim
      (fun a => (at_strip hl hu (.inl rfl) a).1)
      (fun a => (at_strip hl hu (.inr rfl) a).1)⟩
  have hb {j} (hj : j=0 ∨ j=1) :
      (∫ x in strip D.U (D.U+D.e) j, g x) =
        D.e/4 * ∫ t in (0:ℝ)..1, P.earn true t * V.val P.base := by
    simpa only [one_mul] using payment (l := D.U) (n := 1) D.he zero_le_one hl
      (by simpa only [one_mul] using hu) hj g (fun t => P.earn true t * V.val P.base)
      (fun _ _ => rfl)
  have ha : ∫ x in read ⁻¹' I, g x ≤ V.pay (full ⊗ₐ P.base) (center D P) := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioo.preimage read_meas)]
    exact h
  rw [heq,setIntegral_union (disjoint hl hu) (measurable ..) hi.integrableOn hi.integrableOn,
    hb (.inl rfl), hb (.inr rfl),intervalIntegral.integral_mul_const] at ha
  linarith

end
end Shannon.Probe.Mask.Stripe
