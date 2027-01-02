module

public import Shannon.Letter

@[expose] public section

namespace Shannon.Probe
noncomputable section
open Tests Set MeasureTheory Alphabet
open scoped Classical

variable [regime : Policy] {V : Prices} (P : Probe V) {e : ℝ}

def observe (e : ℝ) (b : Bool) (x : UnitAddCircle) : ℝ :=
  let r := rep (-e) x
  if legal e b r then v b r else 2

omit regime in
lemma v_meas (b) : Measurable (v b) := by
  have hm : MeasurableSet {x : ℝ | b = true ∧ x < 0} := by
    cases b
    · simp
    · simp only [true_and]; exact measurableSet_Iio
  exact Measurable.ite hm (measurable_id.add_const _) measurable_id

omit regime in
@[fun_prop] lemma observe_meas (e b) : Measurable (observe e b) :=
  Measurable.ite ((open_legal e b).measurableSet.preimage (rep_meas _))
    ((v_meas b).comp (rep_meas _)) measurable_const

omit regime in
lemma observe_angle (he : 0 < e) (hs : e ≤ 0.4) {b r} (h : legal e b r) :
    observe e b (angle r) = v b r := by
  obtain ⟨h₁,h₂⟩ := range he h
  simp [observe,rep_angle ⟨h₁,by linarith⟩,h]

variable (R : Reading)

lemma read_rank (he : 0 < e) (hs : e ≤ 0.4) (b s) :
    Staged (inside ((P.read R he hs).part b s)) fun x y z =>
      (2^1 : ℕ) • x.1 = (2^1 : ℕ) • y.1 ∧
      observe e b x.1 = observe e b y.1 ∧ observe e b x.1 = observe e b z.1 := by
  let f : (P.read R he hs).base → ℝ := fun x =>
    if b then observe e b x.1 else -observe e b x.1
  have hm : Measurable f := by unfold f; split <;> fun_prop
  have hle : ∀ x y z, inside ((P.read R he hs).part b s) x y z → 2*f y ≤ f x + f z := by
    rintro x y z ⟨⟨r,hr,hx,_⟩,⟨u,hu,hy,_⟩,⟨t,ht,hz,_⟩,eq⟩
    have ha : angle r + angle t = angle u + angle u := by
      rw [hx,hy,hz]; exact congrArg Prod.fst eq
    unfold f
    rw [← hx,← hy,← hz, observe_angle he hs hr, observe_angle he hs hu, observe_angle he hs ht]
    exact middle he hs hr ht hu ha
  apply (Staged.measure f hm hle).mono
  rintro x y z ⟨⟨⟨r,hr,hx,_⟩,⟨u,hu,hy,_⟩,_⟩,h,h'⟩
  have h₁ : observe e b x.1 = observe e b y.1 := by unfold f at h; split at h <;> simpa using h
  have h₂ : observe e b y.1 = observe e b z.1 := by unfold f at h'; split at h' <;> simpa using h'
  refine ⟨?_,h₁,h₁.trans h₂⟩
  rw [← hx,← hy, observe_angle he hs hr, observe_angle he hs hu] at h₁
  rw [← hx,← hy,pow_one,two_smul,two_smul,← double_v b r,← double_v b u,h₁]

def charge (e : ℝ) (b : Bool) (s x : ℝ) :=
  if legal e b x then P.earn b (remain R b s x) else 0

lemma charge_meas (e b s) : Measurable (P.charge R e b s) := by
  exact Measurable.ite (open_legal e b).measurableSet ((P.earn_meas b).comp
    (measurable_const.sub (R.cont.measurable.comp (v_meas b)))) measurable_const

lemma charge_int (e b s) : IntegrableOn (P.charge R e b s) (Ioo (-e) 1) := by
  refine integrable_of_le_of_le (P.charge_meas R e b s).aestronglyMeasurable ?_ ?_
    (integrable_const 0) (integrable_const 1)
  · exact Filter.Eventually.of_forall fun x => by
      unfold charge; split; exact (P.bounds _ _).1; exact le_rfl
  · exact Filter.Eventually.of_forall fun x => by
      unfold charge; split; exact (P.bounds _ _).2; exact zero_le_one

theorem read_earn (he : 0 < e) (hs : e ≤ 0.4) (b s) :
    (∫ x in Ioo (-e) 1, P.charge R e b s x) ≤
      2 * V.val (interval e) * (P.read R he hs).earn b s := by
  let g := observe e b
  let W : Set (ℝ × P.base) := {x | x.1 ∈ Ioo 0 1 ∧ (s - R.f x.1,x.2) ∈ P.sets b}
  have ho : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    ((P.opens b).preimage (show Continuous (fun x : ℝ × P.base =>
      (s - R.f x.1,x.2)) by fun_prop))
  let f := (Ioo (0 : ℝ) 1).indicator (fun u => V.val P.base * P.earn b (s - R.f u))
  have hf : Measurable f := Measurable.indicator (by have := R.cont; fun_prop) measurableSet_Ioo
  have hi : Integrable (f ∘ g) (volume : Measure UnitAddCircle) := by
    have h := ((P.integ b (μ := volume) (show Measurable (fun x : UnitAddCircle => s - R.f (g x))
      by unfold g; have := R.cont; fun_prop)).const_mul (V.val P.base)).indicator
        ((measurableSet_Ioo (a:=0) (b:=1)).preimage (observe_meas e b))
    convert h using 1
    ext x
    simp [Function.comp,f,g,indicator]
  let T := (P.read R he hs).part b s
  have h : (∫ x, f (g x)) ≤ V.pay (interval e ⊗ₐ P.base) T := by
    apply V.integrate (A := interval e) (B := P.base) (g := g) (observe_meas e b)
      ((P.read R he hs).part_open b s).measurableSet (P.read_rank R he hs b s) ho _ hf hi
    · intro y
      by_cases h : y ∈ Ioo (0:ℝ) 1
      · have heq : Prod.mk y ⁻¹' W = P.part b (s - R.f y) := by
          ext x
          exact and_iff_right h
        unfold f
        rw [indicator_of_mem h,earn,mul_div_cancel₀ _ P.pos.ne',heq]
      unfold f
      rw [indicator_of_notMem h]
      exact V.pay_nonneg _ _
    intro x y hy
    have h' : legal e b (rep (-e) x) := by
      by_contra hh
      have hx := hy.1.2
      simp [g,observe,hh] at hx
    have hx : angle (rep (-e) x) = x := by
      unfold rep
      rw [map_add,angle_apply (2 * _),mul_div_cancel_left₀ _ (by norm_num),coe_frac,
        add_sub_cancel]
    exact ⟨_,h',hx,by simpa [remain,g,observe,h'] using hy.2⟩
  have eq : (∫ x, f (g x)) = V.val P.base * (∫ x in Ioo (-e) 1, P.charge R e b s x) / 2 := by
    rw [← integral_const_mul]
    apply integrate_angle _ _ (by linarith)
    intro r hr
    by_cases hh : legal e b r
    · have hl := range he hh
      simp [f,g,observe_angle he hs hh,indicator_of_mem (vrange he hs hh),hl.2,charge,remain,hh]
    simp [g,f,observe,rep_angle hr,hh,charge]
  rw [eq] at h
  have hl := P.pos
  have hI : 0 < V.val (interval e) := (by norm_num : (0:ℝ) < 1/2).trans_le (V.interval_lower he.le)
  change _ ≤ 2 * V.val (interval e) *
    (V.pay (interval e ⊗ₐ P.base) T / V.val (interval e ⊗ₐ P.base))
  rw [V.prod]
  field_simp
  linarith

end
end Shannon.Probe
