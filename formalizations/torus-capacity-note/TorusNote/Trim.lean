module

public import TorusNote.Finite

@[expose] public section

/-!
## The cost of cutting the torus

Keeping all three representatives in an interval of length 1-η
suffices. This gives the factor 1-η in the quantitative converse.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory Set
variable {d q : ℕ} {η : ℝ}

lemma unique_step {x y : UnitAddCircle} {r : ℝ} (e : (r : UnitAddCircle) = x-y)
    (hr : |r| < η) (hx : frac x < 1-η) (hy : frac y < 1-η) :
    frac x - frac y = r := by
  apply sub_eq_zero.mp
  apply short_zero
  · rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_frac, coe_frac, e, sub_self]
  · rw [abs_lt] at hr ⊢
    constructor <;> linarith [(frac_range x).1,(frac_range y).1]

lemma lift_short_ap {x y z : UnitAddCircle} (hx : frac x < 1-η) (hy : frac y < 1-η)
    (hz : frac z < 1-η) (e : x+z = y+y) (hs : ‖x-y‖ < η) :
    frac x + frac z = frac y + frac y := by
  obtain ⟨r,he,hr⟩ := short_rep hs
  have he' : (r : UnitAddCircle) = y-z := by
    rw [he,sub_eq_sub_iff_add_eq_add]
    exact e
  linarith [unique_step he hr hx hy, unique_step he' hr hy hz]

theorem sharp_trim {K : Set (Torus d)} (hs : SmallSteps q η K) (hq : 0 < q)
    (hK : MeasurableSet K) (hp : 0 < η) (hl : η < 1) :
    ∃ S : Set (Torus d), MeasurableSet S ∧ Lifts q S ∧
      (1-η)^d * volume.real K ≤ volume.real S := by
  let s := band 0 (2*(1-η))
  let B : Set (Torus d) := univ.pi (fun _ => (fun x => q • x) ⁻¹' s)
  have hm : MeasurableSet s := (band_open _ _).measurableSet
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => hm.preimage (by fun_prop)
  have hv : volume.real B = (1-η)^d := by
    unfold B
    rw [pi_volume,(nsmul_preserves hq).measureReal_preimage hm.nullMeasurableSet]
    unfold s
    rw [band_volume (by linarith),max_eq_right (by linarith)]
    congr 1
    ring
  have hfrac {x} (hx : x ∈ B) (i : Fin d) : frac (q • x i) < 1-η := by
    obtain ⟨r,⟨hr,hr'⟩,he⟩ := hx i (mem_univ _)
    change angle r = q • x i at he
    rw [← he,angle_apply,frac_coe (by constructor <;> linarith)]
    linarith
  obtain ⟨b,hb⟩ := translated_box hK hB
  rw [hv] at hb
  refine ⟨_,hB.inter (hK.preimage (measurable_const.add measurable_id)),?_,hb⟩
  intro x hx y hy z hz e i
  have hstep : ‖q • ((b+x)-(b+y))‖ < η := hs hx.2 hy.2 hz.2 (by
    change (b+x)+(b+z) = (b+y)+(b+y)
    rw [add_add_add_comm b,add_add_add_comm b y,e])
  rw [add_sub_add_left_eq_sub] at hstep
  refine lift_short_ap (hfrac hx.1 i) (hfrac hy.1 i) (hfrac hz.1 i) ?_ ?_
  · rw [← smul_add,← smul_add]
    exact congrArg (q • ·) (congrFun e i)
  · rw [← smul_sub]
    exact (pi_norm_lt_iff hp).mp hstep i

theorem sharp_mass {K : Set (Torus d)} (hd : 0 < d) (hs : SmallSteps q η K) (hq : 0 < q)
    (hK : MeasurableSet K) (hp : 0 < η) (hl : η < 1) :
    (1-η)^d * volume.real K ≤ cT^d := by
  obtain ⟨S,hm,hL,hv⟩ := sharp_trim hs hq hK hp hl
  rw [← rate_pow hd S] at hv
  exact hv.trans (pow_le_pow_left₀ (rate_nonneg S) (hL.rate hd hq hm) _)

end TorusNote
