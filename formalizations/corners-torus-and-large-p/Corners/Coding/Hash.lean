module

public import Corners.Trim
import Mathlib.Tactic.FinCases

/-!
# Separating lists by a random linear map

Use a uniform circle-valued homomorphism on the free group of labels.
Restrict its values on the first two axes to short arcs. The sum relation
then restricts the third axis for free.
-/

@[expose] public section
noncomputable section
namespace Corners.Coding
open MeasureTheory Set
open scoped Classical

variable {I J : Type}

lemma sample {T : Type} [MeasureSpace T] [IsProbabilityMeasure (volume : Measure T)]
    (s : Finset I) (E : I → Set T) (hE : ∀ i, MeasurableSet (E i))
    {b : ℝ} (h : ∀ i ∈ s, b ≤ volume.real (E i)) :
    ∃ (t : T) (u : Finset I), u ⊆ s ∧ (s.card:ℝ) * b ≤ u.card ∧ ∀ i ∈ u, t ∈ E i := by
  let f (i : I) := (E i).indicator (1 : T → ℝ)
  have hf (i : I) (_ : i ∈ s) : Integrable (f i) := (integrable_const _).indicator (hE i)
  obtain ⟨t,ht⟩ := exists_integral_le (integrable_finsetSum s hf)
  rw [integral_finsetSum _ hf] at ht
  refine ⟨t,s.filter (fun i => t ∈ E i),Finset.filter_subset _ _,le_trans ?_ (ht.trans_eq ?_),
    fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => (h i hi).trans_eq (integral_indicator_one (hE i)).symm
  · rw [Finset.card_filter,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [f,indicator]

variable [Fintype J]

def evaluate (w : J → ℤ) : (J → UnitAddCircle) →+ UnitAddCircle where
  toFun x := ∑ j, w j • x j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]

def hash (x : J → UnitAddCircle) : (J → ℤ) →+ UnitAddCircle where
  toFun w := ∑ j, w j • x j
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

lemma uniform {w : J → ℤ} (hw : w ≠ 0) : MeasurePreserving (evaluate w) := by
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun x : J → UnitAddCircle => ∑ j, w j • x j)
    fun_prop
  · obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := not_forall.mp (fun h => hw (funext h))
    intro y
    refine ⟨fun i => if i = j then DivisibleBy.div y (w j) else 0, ?_⟩
    change ∑ i, w i • (if i = j then DivisibleBy.div y (w j) else 0) = y
    rw [Finset.sum_eq_single j]
    · simpa using DivisibleBy.div_cancel y hj
    · intro i _ hi; simp [hi]
    · simp
  · simp

def conflict (a : ℝ) (w : J → ℤ) :=
  evaluate w ⁻¹' Metric.closedBall (0 : UnitAddCircle) (4*a)

lemma conflict_meas (a : ℝ) (w : J → ℤ) : MeasurableSet (conflict a w) := by
  have h : Continuous (evaluate w) := by
    change Continuous (fun x : J → UnitAddCircle => ∑ j, w j • x j)
    fun_prop
  exact measurableSet_closedBall.preimage h.measurable

lemma conflict_le {a : ℝ} (ha : 0 ≤ a) {w : J → ℤ} (hw : w ≠ 0) :
    volume.real (conflict a w) ≤ 8*a := by
  rw [conflict,(uniform hw).measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    measureReal_def,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
  linarith [min_le_right (1:ℝ) (2*(4*a))]

abbrev Axis := Fin 3

lemma avoid (s : Finset I) (F : Axis → I → Finset (J → ℤ))
    (hz : ∀ a i, 0 ∉ F a i) {b : ℝ} (hb : 0 < b)
    (hs : ∀ a i, ((F a i).card:ℝ)*b ≤ 1) :
    ∃ (x : J → UnitAddCircle) (t : Finset I), t ⊆ s ∧ (s.card:ℝ)/2 ≤ t.card ∧
      ∀ i ∈ t, ∀ a w, w ∈ F a i → 4*(b/48) < ‖hash x w‖ := by
  let B (a) (i) := ⋃ w ∈ F a i, conflict (b/48) w
  let E (i) := (⋃ a, B a i)ᶜ
  have hm (i) : MeasurableSet (E i) := (MeasurableSet.iUnion fun a =>
    (F a i).measurableSet_biUnion fun w _ => conflict_meas _ w).compl
  have h (i) (_ : i ∈ s) : 1/2 ≤ volume.real (E i) := by
    have ha (a) : volume.real (B a i) ≤ 1/6 := by
      apply (measureReal_biUnion_finset_le _ _).trans
      have h : ∀ w ∈ F a i, volume.real (conflict (b/48) w) ≤ 8*(b/48) := by
        intro w hw
        exact conflict_le (by positivity) (fun he => hz a i (he ▸ hw))
      apply (Finset.sum_le_sum h).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith [hs a i]
    have he := (measureReal_iUnion_fintype_le (fun a => B a i)).trans
      (Finset.sum_le_sum fun a _ => ha a)
    have hv := measureReal_add_measureReal_compl (μ := volume) (hm i)
    rw [probReal_univ,show (E i)ᶜ = ⋃ a, B a i from compl_compl _] at hv
    simp only [Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul] at he
    norm_num at he
    linarith
  obtain ⟨x,t,ht,hx,hs⟩ := sample s E hm h
  refine ⟨x,t,ht,by simpa [div_eq_mul_inv] using hx,?_⟩
  intro i hi a w hw
  apply lt_of_not_ge
  intro he
  exact hs i hi (mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ⟨w,hw,by
    rw [conflict,mem_preimage,Metric.mem_closedBall,dist_zero_right]; exact he⟩⟩)

end Corners.Coding
