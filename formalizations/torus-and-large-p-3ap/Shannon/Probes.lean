module

public import Shannon.Sections
public import Shannon.Scores

@[expose] public section

/-!
# Auxiliary interval tests on the torus

A probe uses a common auxiliary alphabet for the two endpoint
requests and the middle request. We charge each test relative
to the value of this alphabet, so unused coordinates pay one.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet Filter

def rep (l : ℝ) (x : UnitAddCircle) := l + 2 * frac (x - angle l)

@[fun_prop] lemma rep_meas (l : ℝ) : Measurable (rep l) := by unfold rep; fun_prop

lemma rep_angle {x l : ℝ} (h : x ∈ Ioo l (l+2)) : rep l (angle x) = x := by
  unfold rep
  rw [← map_sub,angle_apply,frac_coe]
  · ring
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

abbrev interval (e : ℝ) := full.cut (band (-e) 1)

lemma interval_support (e : ℝ) : (interval e).support = band (-e) 1 :=
  cut_support (band_open _ _).measurableSet

variable [regime : Policy]

lemma Prices.interval_lower (V : Prices) {e : ℝ} (he : 0 ≤ e) : 1/2 ≤ V.val (interval e) := by
  let E := band 0 1
  have hs : Separates (multiplier 0) E := by
    have h : Staged (inside E) (fun x y z => inside E x y z ∧ rep 0 x = rep 0 y ∧
        rep 0 y = rep 0 z) := by
      apply Staged.measure _ (rep_meas _)
      rintro _ _ _ ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,rfl⟩,⟨z,⟨hz,hz'⟩,rfl⟩,h⟩
      rw [← map_add,← map_add] at h
      have hg := angle_inj (by linarith) (by linarith) h
      rw [rep_angle ⟨hx,by linarith⟩,rep_angle ⟨hy,by linarith⟩,rep_angle ⟨hz,by linarith⟩]
      linarith
    apply h.mono
    rintro _ _ _ ⟨⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,rfl⟩,_⟩,he,_⟩
    rw [rep_angle ⟨hx,by linarith⟩,rep_angle ⟨hy,by linarith⟩] at he
    rw [he]
  have ht : (interval e).Accepts 0 E := by
    refine ⟨(band_open _ _).measurableSet,?_,0,Staged.tested hs⟩
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    rw [interval_support,multiplier_zero,one_smul]
    exact ⟨x,⟨by linarith,hx'⟩,rfl⟩
  refine le_trans ?_ (ht.le.trans (V.bounds _).1)
  change _ ≤ volume.real (band 0 1)
  rw [band_volume (by norm_num)]
  norm_num

lemma Prices.slice_meas (V : Prices) {A : Alphabet} [TopologicalSpace A]
    [OpensMeasurableSpace A] [T2Space A] [Measure.InnerRegularCompactLTTop (volume : Measure A)]
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {E : Set (Y × A)} (h : IsOpen E) :
    Measurable fun s : Y => V.pay A (Prod.mk s ⁻¹' E) := by
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change r < V.pay A (Prod.mk x ⁻¹' E) at hx
  have hm : MeasurableSet (Prod.mk x ⁻¹' E) :=
    (h.preimage (continuous_const.prodMk continuous_id)).measurableSet
  obtain ⟨F,hs,hc,hl⟩ := V.pay_compact hm (sub_pos.mpr hx)
  rw [sub_sub_cancel] at hl
  obtain ⟨u,v,hu,_,hx',hf,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hc h
    (by rintro ⟨z,y⟩ ⟨rfl,hy⟩; exact hs hy)
  refine ⟨u,fun y hy => hl.trans_le (V.pay_mono hc.measurableSet ?_
      (fun b hb => huv ⟨hy,hf hb⟩)),hu,hx' (mem_singleton _)⟩
  exact (h.preimage (continuous_const.prodMk continuous_id)).measurableSet

structure Probe (V : Prices) where
  base : Alphabet
  [top : TopologicalSpace base]
  [compact : CompactSpace base]
  [t2 : T2Space base]
  [second : SecondCountableTopology base]
  [borel : BorelSpace base]
  op : IsOpen base.support
  pos : 0 < V.val base
  sets : Bool → Set (ℝ × base)
  opens : ∀ b, IsOpen (sets b)
  sub : ∀ b t, t ∈ sets b → t.2 ∈ base.support
  mixed : ∀ {s u t : ℝ} {x y z : base}, s+t ≤ 2*u →
    (s,x) ∈ sets false → (u,y) ∈ sets true → (t,z) ∈ sets false → x+z ≠ y+y

attribute [instance] Probe.top Probe.compact Probe.t2 Probe.second Probe.borel

namespace Probe

variable {V : Prices} (P : Probe V)
abbrev part (b : Bool) (s : ℝ) := Prod.mk s ⁻¹' P.sets b

def earn (b : Bool) (s : ℝ) := V.pay P.base (P.part b s) / V.val P.base

lemma part_open (b s) : IsOpen (P.part b s) :=
  (P.opens b).preimage (continuous_const.prodMk continuous_id)

lemma bounds (b s) : P.earn b s ∈ Icc (0:ℝ) 1 := by
  have h : P.part b s ⊆ P.base.support := fun _ hx => P.sub b _ hx
  exact ⟨div_nonneg (V.pay_nonneg _ _) P.pos.le,(div_le_one P.pos).mpr
    ((V.pay_mono (P.part_open b s).measurableSet P.base.measurable h).trans_eq
      (V.pay_full _))⟩

@[fun_prop] lemma earn_meas (b) : Measurable (P.earn b) :=
  (V.slice_meas (P.opens b)).div_const _

lemma integ (b) {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => P.earn b (f x)) μ :=
  integrable_of_le_of_le ((P.earn_meas b).comp hf).aestronglyMeasurable
    (Eventually.of_forall fun _ => (P.bounds _ _).1)
    (Eventually.of_forall fun _ => (P.bounds _ _).2)
    (integrable_const 0) (integrable_const 1)

end Probe
end
end Shannon
