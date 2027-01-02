module

public import Corners.Coding.Hash

/-! # One round of pruning -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open MeasureTheory Set
open scoped Classical

variable {I J U : Type}

lemma narrow (s : Finset I) (f : Axis → I → UnitAddCircle)
    (hf : ∀ i, f 0 i + f 1 i + f 2 i = 0) {a : ℝ} (ha : 0 ≤ a) (hu : 2*a ≤ 1) :
    ∃ t : Finset I, t ⊆ s ∧ (s.card:ℝ) * (2*a)^2 ≤ t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, ∀ l, ‖f l i - f l j‖ ≤ 4*a := by
  let B := Metric.closedBall (0 : UnitAddCircle) a
  let E (i : I) := (fun z : UnitAddCircle × UnitAddCircle => z.1 + f 0 i) ⁻¹' B ∩
    (fun z => z.2 + f 1 i) ⁻¹' B
  have hm (i) : MeasurableSet (E i) := (measurableSet_closedBall.preimage (by fun_prop)).inter
    (measurableSet_closedBall.preimage (by fun_prop))
  have h (i : I) (_ : i ∈ s) : (2*a)^2 ≤ volume.real (E i) := by
    have H := ((measurePreserving_add_right volume (f 0 i)).prod
      (measurePreserving_add_right volume (f 1 i))).measureReal_preimage
        (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet
        (s := B ×ˢ B)
    refine le_of_eq (Eq.trans ?_ H.symm)
    rw [measureReal_prod_prod,sq]
    have e : volume.real B = 2*a := by
      unfold B
      rw [measureReal_def,AddCircle.volume_closedBall,min_eq_right hu,
        ENNReal.toReal_ofReal (by positivity)]
    rw [e]
  have : IsProbabilityMeasure (volume : Measure (UnitAddCircle × UnitAddCircle)) :=
    ⟨by rw [Measure.volume_eq_prod,← univ_prod_univ,Measure.prod_prod]; simp⟩
  obtain ⟨z,t,ht,hb,hz⟩ := sample s E hm h
  refine ⟨t,ht,hb,?_⟩
  intro i hi j hj l
  have k {x y u : UnitAddCircle} (hx : u+x ∈ B) (hy : u+y ∈ B) :
      ‖x-y‖ ≤ 2*a := by
    rw [show x-y = (u+x)-(u+y) by abel]
    unfold B at hx hy
    rw [Metric.mem_closedBall,dist_zero_right] at hx hy
    linarith [norm_sub_le (u+x) (u+y)]
  have h₀ := k (hz i hi).1 (hz j hj).1
  have h₁ := k (hz i hi).2 (hz j hj).2
  fin_cases l
  · exact h₀.trans (by linarith)
  · exact h₁.trans (by linarith)
  · have he : f 2 i - f 2 j = (f 0 j-f 0 i) + (f 1 j-f 1 i) := by
      have hi' := eq_neg_of_add_eq_zero_right (hf i)
      have hj' := eq_neg_of_add_eq_zero_right (hf j)
      rw [hi',hj']; abel
    change ‖f 2 i - f 2 j‖ ≤ _
    rw [he,← neg_sub,← neg_sub (f 1 i)]
    apply (norm_add_le _ _).trans
    rw [norm_neg,norm_neg]
    linarith

def choices (s : Finset I) (X : I → U) (Y : I → J) (i : I) :=
  (s.filter (fun j => X j = X i)).image Y

lemma mem_choices {s : Finset I} {X : I → U} {Y : I → J} {i : I} {y : J} :
    y ∈ choices s X Y i ↔ ∃ j ∈ s, X j = X i ∧ Y j = y := by
  simp [choices,and_assoc]

def Determines (s : Finset I) (X : Axis → I → U) (Y : Axis → I → J) : Prop :=
  ∀ a i, i ∈ s → ∀ j, j ∈ s → X a i = X a j → Y a i = Y a j

theorem prune [Fintype J] (s : Finset I) (X : Axis → I → U) (Y : Axis → I → J → ℤ)
    (hy : ∀ i, Y 0 i + Y 1 i + Y 2 i = 0) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (h : ∀ a i, ((choices s (X a) (Y a) i).card:ℝ)*b ≤ 1) :
    ∃ t : Finset I, t ⊆ s ∧ (s.card:ℝ)*b^2 ≤ 1152*t.card ∧ Determines t X Y := by
  let F a i := ((choices s (X a) (Y a) i).image (fun w => Y a i - w)).erase 0
  have f (a i) : ((F a i).card:ℝ)*b ≤ 1 := by
    apply le_trans _ (h a i)
    apply mul_le_mul_of_nonneg_right _ hb.le
    apply Nat.cast_le.mpr
    exact Finset.card_erase_le.trans Finset.card_image_le
  obtain ⟨x,t,ht,hs,hx⟩ := avoid s F (fun _ _ => Finset.notMem_erase _ _) hb f
  obtain ⟨u,hu,ht',he⟩ := narrow t (fun a i => hash x (Y a i))
    (fun i => by rw [← map_add,← map_add,hy,map_zero]) (a := b/48) (by positivity) (by linarith)
  refine ⟨u,hu.trans ht,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]
  · intro a i hi j hj hij
    by_contra hn
    have hj' : Y a j ∈ choices s (X a) (Y a) i :=
      mem_choices.mpr ⟨j,ht (hu hj),hij.symm,rfl⟩
    have hp : Y a i - Y a j ∈ F a i :=
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hn,Finset.mem_image_of_mem _ hj'⟩
    have h' := hx i (hu hi) a _ hp
    rw [map_sub] at h'
    exact h'.not_ge (he i hi j hj a)

end Corners.Coding
