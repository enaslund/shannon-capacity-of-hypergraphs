module

public import Corners.Riesz.Balance

/-! # Splitting a ball triple according to the largest radius -/

@[expose] public section
noncomputable section
namespace Corners.Ball
open Set MeasureTheory Riesz

variable {d : ℕ}

def ties (d : ℕ) := {p : Vec d × Vec d | rad p.1 = rad p.2}

lemma ties_meas : MeasurableSet (ties d) :=
  measurableSet_eq_fun (rad_continuous.measurable.comp measurable_fst)
    (rad_continuous.measurable.comp measurable_snd)

lemma ties_null (hd : 0 < d) : volume (ties d) = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.volume_eq_prod,Measure.prod_apply ties_meas]
  have e (x : Vec d) : volume (Prod.mk x ⁻¹' ties d) = 0 := by
    have h : Prod.mk x ⁻¹' ties d =
        WithLp.toLp 2 ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (rad x) := by
      ext y
      simp [ties,rad,eq_comm]
    rw [h,(PiLp.volume_preserving_toLp _).measure_preimage
      Metric.isClosed_sphere.measurableSet.nullMeasurableSet,Measure.addHaar_sphere]
  simp [e]

def order (d : ℕ) := {p : Vec d × Vec d | rad p.1 ≤ 1 ∧ rad p.2 ≤ rad p.1}
def largest (d : ℕ) := {p : Vec d × Vec d | p ∈ order d ∧ rad (p.1+p.2) ≤ rad p.1}

lemma order_region : Region (order d) := by
  apply (ball.prod ball : Region (disk d 1 ×ˢ disk d 1)).sub
  · exact (disk_meas.preimage measurable_fst).inter (measurableSet_le
      (rad_continuous.measurable.comp measurable_snd) (rad_continuous.measurable.comp measurable_fst))
  · exact fun _ h => ⟨h.1,h.2.trans h.1⟩

lemma largest_region : Region (largest d) :=
  order_region.inter (measurableSet_le
    (rad_continuous.measurable.comp (measurable_fst.add measurable_snd))
    (rad_continuous.measurable.comp measurable_fst))

lemma order_volume (hd : 0 < d) : vol d 1 ^ 2 = 2 * volume.real (order d) := by
  have f : MeasurePreserving (@Prod.swap (Vec d) (Vec d)) := Measure.measurePreserving_swap
  have e : disk d 1 ×ˢ disk d 1 = order d ∪ Prod.swap ⁻¹' order d := by
    ext ⟨x,y⟩
    simp only [mem_prod,disk,order,mem_ofPred_eq,mem_union,mem_preimage,Prod.fst_swap,Prod.snd_swap]
    grind
  have h : AEDisjoint volume (order d) (Prod.swap ⁻¹' order d) :=
    measure_mono_null (show order d ∩ Prod.swap ⁻¹' order d ⊆ ties d from
      fun _ e => le_antisymm e.2.2 e.1.2) (ties_null hd)
  have g := order_region.pre f
  rw [vol,sq,← mass_prod,e,measureReal_union₀ g.meas.nullMeasurableSet h order_region.fin g.fin,
    f.measureReal_preimage order_region.meas.nullMeasurableSet,two_mul]

lemma largest_volume (hd : 0 < d) : J d 1 1 1 = 3 * volume.real (largest d) := by
  let f (z : Vec d × Vec d) := (z.1+z.2,-z.1)
  have hp : MeasurePreserving f := measurePreserving_add_prod_neg_right volume volume
  have he (z : Vec d × Vec d) : f (f z) = (z.2,-(z.1+z.2)) := by
    simp [f]
  let M := largest d
  let N := f ⁻¹' M
  let L := f ⁻¹' N
  have n : Region N := largest_region.pre hp
  have l : Region L := n.pre hp
  have a (z : Vec d × Vec d) : z ∈ N ↔
      rad (z.1+z.2) ≤ 1 ∧ rad z.1 ≤ rad (z.1+z.2) ∧ rad z.2 ≤ rad (z.1+z.2) := by
    simp [N,M,f,largest,order,and_assoc]
  have b (z : Vec d × Vec d) : z ∈ L ↔
      rad z.2 ≤ 1 ∧ rad (z.1+z.2) ≤ rad z.2 ∧ rad z.1 ≤ rad z.2 := by
    change f (f z) ∈ largest _ ↔ _
    rw [he]
    simp only [largest,order,mem_ofPred_eq,and_assoc,rad_neg,
      show z.2 + -(z.1+z.2) = -z.1 by abel]
  have e : sumsIn (disk d 1) (disk d 1) (disk d 1) = M ∪ (N ∪ L) := by
    ext z
    rw [mem_union,mem_union,a,b]
    simp only [M,largest,order,sumsIn,disk,mem_ofPred_eq]
    grind
  have hn : AEDisjoint volume N L := by
    apply measure_mono_null (t := (f ∘ f) ⁻¹' ties d)
    · rintro z ⟨hz,hz'⟩
      change f (f z) ∈ ties _
      rw [he]
      change rad z.2 = rad (-(z.1+z.2))
      rw [rad_neg]
      exact le_antisymm ((a z).mp hz).2.2 ((b z).mp hz').2.1
    · rw [(hp.comp hp).measure_preimage ties_meas.nullMeasurableSet,ties_null hd]
  have hm : AEDisjoint volume M (N ∪ L) := by
    apply measure_mono_null (t := (f ⁻¹' ties d) ∪ ties d)
    · rintro z ⟨hz,hz'|hz'⟩
      · left
        change rad (z.1+z.2) = rad (-z.1)
        rw [rad_neg]
        exact le_antisymm hz.2 ((a z).mp hz').2.1
      · exact Or.inr (le_antisymm ((b z).mp hz').2.2 hz.1.2)
    · exact measure_union_null (by rw [hp.measure_preimage ties_meas.nullMeasurableSet,ties_null hd])
        (ties_null hd)
  rw [J,e,measureReal_union₀ (n.union l).meas.nullMeasurableSet hm largest_region.fin
      (n.union l).fin,measureReal_union₀ l.meas.nullMeasurableSet hn n.fin l.fin,
      show volume.real L = volume.real N from hp.measureReal_preimage n.meas.nullMeasurableSet,
      show volume.real N = volume.real M from hp.measureReal_preimage largest_region.meas.nullMeasurableSet]
  unfold M
  ring

end Corners.Ball
