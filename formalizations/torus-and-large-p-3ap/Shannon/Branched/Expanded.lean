module

public import Shannon.Tally
public import Shannon.Spare.Tags

@[expose] public section

/-!
# A second endpoint option

At an endpoint one may also use the negative part of the interval.
Represent such a letter by a number just below two. A reserve test on
a separate factor pays for the extra comparisons within this interval.
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral Tests

variable [regime : Policy] {V : Prices} (P T : Probe V) {e : ℝ}

def outer (e : ℝ) (b : Bool) : Set (ℝ × UnitAddCircle × P.base) :=
  if b then P.row straight e true else
    {x | ∃ t, t ∈ Ioo 0 1 ∪ Ioo (2-e) 2 ∧ angle t = x.2.1 ∧ (x.1-t,x.2.2) ∈ P.sets false}

lemma outer_open (e b) (he : 0 < e) : IsOpen (P.outer e b) := by
  cases b
  · let g : (ℝ × ℝ × P.base) → ℝ × UnitAddCircle × P.base := Prod.map id (Prod.map angle id)
    have hg : IsOpenMap g := IsOpenMap.id.prodMap (angle_open.prodMap IsOpenMap.id)
    let U : Set (ℝ × ℝ × P.base) := {x | x.2.1 ∈ Ioo 0 1 ∪ Ioo (2-e) 2 ∧
      (x.1-x.2.1,x.2.2) ∈ P.sets false}
    have h : P.outer e false = g '' U := by
      ext ⟨s,x,y⟩
      constructor
      · rintro ⟨t,ht,rfl,h'⟩
        exact ⟨(s,t,y),⟨ht,h'⟩,rfl⟩
      rintro ⟨⟨s,r,t⟩,⟨hr,h'⟩,hg'⟩
      rw [← hg']
      exact ⟨r,hr,rfl,h'⟩
    rw [h]
    exact hg _ (((isOpen_Ioo.union isOpen_Ioo).preimage (continuous_fst.comp continuous_snd)).inter
      ((P.opens false).preimage (show Continuous (fun x : ℝ × ℝ × P.base =>
        (x.1-x.2.1,x.2.2)) by fun_prop)))
  exact P.open_row straight he _

def expanded (he : 0 < e) (hs : e ≤ 0.4) : Probe V where
  base := interval e ⊗ₐ P.base
  op := (show IsOpen (interval e).support by rw [interval_support]; exact band_open _ _).prod P.op
  pos := (P.read straight he hs).pos
  sets := P.outer e
  opens b := P.outer_open e b he
  sub b x h := by
    cases b
    · obtain ⟨r,hr,hx,h⟩ := h
      refine ⟨?_,P.sub _ _ h⟩
      rw [interval_support]
      rcases hr with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨r,⟨by linarith,b⟩,hx⟩
      exact ⟨r-2,⟨by linarith,by linarith⟩,by rw [map_sub,angle_two,sub_zero,hx]⟩
    exact (P.read straight he hs).sub true x h
  mixed := by
    rintro s u t x y z h ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩ ⟨c,hc,hc',hz⟩ eq
    have ht : angle (a+c) = angle (v true b + v true b) := by
      rw [map_add,map_add,double_v,ha',hb',hc']
      exact congrArg Prod.fst eq
    have hle : 2 * v true b ≤ a+c := by
      by_contra! hg
      have hp : 0 < a+c := by rcases ha with h|h <;> rcases hc with k|k <;> linarith [h.1,k.1]
      have hq := (vrange he hs hb).2
      linarith [angle_inj (by linarith) (by linarith) ht]
    change (u-v true b,y.2) ∈ P.sets true at hy
    exact P.mixed (by dsimp; linarith) hx hy hz (congrArg Prod.snd eq)

lemma regular_le (he : 0 < e) (hs : e ≤ 0.4) (b s) :
    (P.read straight he hs).earn b s ≤ (P.expanded he hs).earn b s := by
  apply div_le_div_of_nonneg_right _ (P.read straight he hs).pos.le
  apply V.pay_mono ((P.read straight he hs).part_open _ _).measurableSet
    ((P.expanded he hs).part_open _ _).measurableSet
  cases b
  · rintro x ⟨r,hr,h,h'⟩
    exact ⟨r,Or.inl hr,h,h'⟩
  exact Set.Subset.rfl

def digit (t : ℝ) := if t < 1 then 1-t else 3-t

omit regime in
@[fun_prop] lemma digit_meas : Measurable digit :=
  Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)

def panel (e s : ℝ) : Set (ℝ × P.base × T.base) :=
  {x | (x.1,x.2.2) ∈ T.start e 1 0 ∧ (s-digit x.1,x.2.1) ∈ P.sets false}

lemma panel_open (e s) (hs : e ≤ 0.4) : IsOpen (P.panel T e s) := by
  have hr (r : ℝ) : IsOpen {x : ℝ × P.base × T.base | (s-(r-x.1),x.2.1) ∈ P.sets false} :=
    (P.opens _).preimage (show Continuous (fun x : ℝ × P.base × T.base =>
      (s-(r-x.1),x.2.1)) by fun_prop)
  have hw := (T.start_open e 1 0).preimage (show Continuous (fun x : ℝ × P.base × T.base =>
      (x.1,x.2.2)) by fun_prop)
  convert hw.inter (((isOpen_lt continuous_fst (continuous_const (y := (1:ℝ)))).inter (hr 1)).union
      ((isOpen_lt (continuous_const (y := (1:ℝ))) continuous_fst).inter (hr 3))) using 1
  ext x
  simp only [panel,mem_ofPred_eq,mem_inter_iff,mem_union,mem_preimage,digit]
  by_cases h : x.1 < 1
  · simp [h,not_lt.mpr h.le]
  by_cases h' : 1 < x.1
  · simp [h,h']
  have hh : (x.1,x.2.2) ∉ T.start e 1 0 := by
    rintro ((⟨⟨_,a⟩,_⟩|⟨⟨_,a⟩,_⟩)|⟨⟨a,_⟩,_⟩) <;> dsimp at a <;> linarith
  simp [hh]

def receipt (e s t : ℝ) := P.earn false (s-digit t) * T.payoff e 1 0 t

lemma receipt_bound (hs : e ≤ 0.4) (s t : ℝ) :
    V.val P.base * V.val T.base * P.receipt T e s t ≤
      V.pay (P.base ⊗ₐ T.base) (Prod.mk t ⁻¹' P.panel T e s) := by
  have hw := ((T.start_open e 1 0).preimage
    ((continuous_const (y := t)).prodMk continuous_id)).measurableSet
  change MeasurableSet (Prod.mk t ⁻¹' T.start e 1 0) at hw
  have h : Prod.mk t ⁻¹' P.panel T e s =
      P.part false (s-digit t) ×ˢ (Prod.mk t ⁻¹' T.start e 1 0) := by
    ext x
    exact and_comm
  rw [h,V.pay_prod (P.part_open _ _).measurableSet hw,receipt,mul_mul_mul_comm,
    earn,mul_div_cancel₀ _ P.pos.ne']
  exact mul_le_mul_of_nonneg_left (T.payoff_bound (by linarith) _ _ _) (V.pay_nonneg _ _)

lemma payoff_unit (hs : e ≤ 0.4) (t : ℝ) : T.payoff e 1 0 t ∈ Icc (0:ℝ) 1 := by
  simp only [payoff,indicator,mem_Ioo]
  have h := T.bounds false (1*(t/e)+0)
  have k := T.bounds true (1*((t-1)/e)+0)
  simp only [mem_Icc] at *
  have ha : 2*e ≤ 1 := by linarith
  split_ifs <;> grind

lemma receipt_meas (e s) : Measurable (P.receipt T e s) :=
  ((P.earn_meas false).comp (measurable_const.sub digit_meas)).mul (T.payoff_meas _ _ _)

lemma receipt_int (hs : e ≤ 0.4) (s : ℝ) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) :
    Integrable (P.receipt T e s ∘ g) μ :=
  integrable_of_le_of_le ((P.receipt_meas T _ _).comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (P.bounds _ _).1 (T.payoff_unit hs _).1)
    (Filter.Eventually.of_forall fun _ =>
      (mul_le_of_le_one_left (T.payoff_unit hs _).1 (P.bounds _ _).2).trans (T.payoff_unit hs _).2)
    (integrable_const 0) (integrable_const 1)

lemma receipt_local (hs : e ≤ 0.4) (s) : Mesh.LocalInt (P.receipt T e s) := by
  intro a b
  exact ⟨P.receipt_int T hs s measurable_id,P.receipt_int T hs s measurable_id⟩

lemma expanded_earn (he : 0 < e) (hs : e ≤ 0.4) (s : ℝ) :
    (∫ t in (0:ℝ)..1+e, P.receipt T e s t) ≤
      2*V.val (interval e)*(P.expanded he hs).earn false s := by
  let g (x : UnitAddCircle) := 1-rep (-e) x
  have hg : Measurable g := (rep_meas _).const_sub _
  let K := Prod.map g id ⁻¹' P.panel T e s
  have ho := P.panel_open T e s hs
  have hm : MeasurableSet K := ho.measurableSet.preimage (hg.prodMap measurable_id)
  have h1 (x : UnitAddCircle) : angle (g x) = angle 1 - x := by
    unfold g; rw [map_sub,angle_rep]
  have hr : Staged (inside K) fun x y z =>
      (2^0 : ℕ) • x.1 = (2^0 : ℕ) • y.1 ∧ g x.1 = g y.1 ∧ g x.1 = g z.1 := by
    have hh : ∀ x y z, inside K x y z → 2*g y.1 ≤ g x.1 + g z.1 := by
      rintro x y z ⟨hx,hy,hz,eq⟩
      apply T.start_le he (by linarith) (k := 1) (c := 0) (x := x.2.2) (y := y.2.2) (z := z.2.2)
        hx.1 hy.1 hz.1 _ (congrArg (fun v => v.2.2) eq)
      change angle (g x.1) + angle (g z.1) = angle (g y.1) + angle (g y.1)
      rw [h1,h1,h1,sub_add_sub_comm,sub_add_sub_comm (angle 1) y.1,
        show x.1+z.1=y.1+y.1 from congrArg Prod.fst eq]
    apply (Staged.measure (g ∘ Prod.fst) (hg.comp measurable_fst) hh).mono
    rintro x y z ⟨_,h,h'⟩
    have hx := congrArg angle (show g x.1 = g y.1 from h)
    rw [h1,h1] at hx
    exact ⟨congrArg _ (sub_right_injective hx),h,h.trans h'⟩
  have ht := (P.receipt_int T hs s (μ := volume) hg).const_mul (V.val P.base * V.val T.base)
  have h := V.integrate (A := interval e) (B := P.base ⊗ₐ T.base) hg hm hr ho
    (fun _ _ => id) (f := fun t => V.val P.base * V.val T.base * P.receipt T e s t)
    (measurable_const.mul (P.receipt_meas T e s)) ht (P.receipt_bound T hs s)
  let E := (P.expanded he hs).part false s
  have hK : V.pay (interval e ⊗ₐ P.base ⊗ₐ T.base) K ≤
      V.pay ((interval e ⊗ₐ P.base) ⊗ₐ T.base) (E ×ˢ T.base.support) := by
    apply V.pay_map (measurePreserving_prodAssoc _ _ _) MeasurableEquiv.prodAssoc.injective
      (fun _ _ => rfl) hm (((P.expanded he hs).part_open _ _).measurableSet.prod T.base.measurable)
    rintro ⟨⟨x,y⟩,z⟩ ⟨hz,hy⟩
    change (g x,z) ∈ T.start e 1 0 at hz
    change (s-digit (g x),y) ∈ P.sets false at hy
    obtain ⟨⟨a,b⟩,h'⟩ := T.start_range he (by linarith) hz
    change 0 < g x at a
    change g x < 1+e at b
    refine ⟨⟨digit (g x),?_,?_,hy⟩,h'⟩
    · unfold digit
      split
      · left; constructor <;> linarith
      have hh : 1 < g x := by
        rcases hz with (⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩ <;> dsimp at h <;> linarith [h.1,h.2]
      right; constructor <;> linarith
    rw [digit]
    split
    · rw [map_sub,h1,sub_sub_cancel]
    rw [show (3:ℝ)=2+1 by norm_num,map_sub,map_add,angle_two,zero_add,h1,sub_sub_cancel]
  replace h := (h.trans hK).trans_eq (V.pay_prod (A := interval e ⊗ₐ P.base)
    (B := T.base) (E := E) ((P.expanded he hs).part_open _ _).measurableSet T.base.measurable)
  rw [V.pay_full] at h
  rw [MeasureTheory.integral_const_mul,angle_integral (-e), integral_congr_Ioo_of_le
      (g := fun r => P.receipt T e s (1-r)) (by linarith)
      (fun r hr => by simp [g,rep_angle hr]),integral_comp_sub_left,
      show (1:ℝ)-(-e+2)=1+e-2 by ring,sub_neg_eq_add] at h
  have hi := P.receipt_local T hs s
  have htail : (∫ x in 1+e-2..0, P.receipt T e s x) = 0 := by
    rw [integral_congr_Ioo_of_le (g := fun _ => 0) (by linarith) ?_,intervalIntegral.integral_zero]
    intro x hx
    simp [receipt,payoff,indicator,show ¬0<x by linarith [hx.2],
      show ¬2*e<x by linarith [hx.2],show ¬1<x by linarith [hx.2]]
  rw [← integral_add_adjacent_intervals (hi _ 0) (hi _ _),htail,zero_add] at h
  have ha : 0 < V.val (interval e) := by linarith [V.interval_lower he.le]
  change _ ≤ 2*V.val (interval e)*(V.pay (interval e ⊗ₐ P.base) E /
    V.val (interval e ⊗ₐ P.base))
  have hp := P.pos
  have hq := T.pos
  rw [V.prod]
  field_simp
  apply le_of_mul_le_mul_right _ hq
  linarith

end
end Shannon.Probe

