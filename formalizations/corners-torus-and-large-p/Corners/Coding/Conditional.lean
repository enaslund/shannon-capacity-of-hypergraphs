module

public import Corners.Coding.Weights

/-! # Conditional probabilities for countable laws -/

public section
noncomputable section
namespace Corners.Coding
open Finset Real
open scoped Classical

variable {I U V : Type} {P : I → ℝ}

lemma atom_sum (hs : Summable P) (X : I → U) (x : U) :
    HasSum (fun i => if X i = x then P i else 0) (atomMass P X x) := by
  have h : Summable (fun i => if X i = x then P i else 0) :=
    hs.indicator {i | X i = x}
  exact h.hasSum

lemma atom_nn (hn : ∀ i, 0 ≤ P i) (X : I → U) (x) : 0 ≤ atomMass P X x :=
  tsum_nonneg fun i => ite_nonneg (hn i) le_rfl

lemma atom_ge (hn : ∀ i, 0 ≤ P i) (hs : Summable P) (X : I → U) (i) :
    P i ≤ atomMass P X (X i) := by
  simpa [atomMass] using (atom_sum hs X (X i)).summable.le_tsum i
    (fun j _ => ite_nonneg (hn j) le_rfl)

lemma atom_split (hn : ∀ i, 0 ≤ P i) (hs : Summable P) (X : I → U) (Y : I → V) (x : U)
    (s : Finset V) :
    ∑ y ∈ s, atomMass P (fun j => (X j,Y j)) (x,y) ≤ atomMass P X x := by
  apply hasSum_le _ (hasSum_sum fun y _ => atom_sum hs (fun j => (X j,Y j)) (x,y))
    (atom_sum hs X x)
  intro i
  by_cases hx : X i = x
  · simp [hx,Finset.sum_ite_eq]
    split <;> simp [hn]
  · simp [hx]

lemma conditional_cost (hn : ∀ i, 0 ≤ P i) (hs : Summable P) (X : I → U) (Y : I → V) :
    Cost X Y (conditional P Y X) := by
  have h (x : U) (y : V) := div_nonneg
    (atom_nn hn (fun j => (X j,Y j)) (x,y)) (atom_nn hn X x)
  refine ⟨fun i => h _ _,fun i => ⟨_,⟨h (X i),?_⟩,?_⟩⟩
  · intro s
    rw [← sum_div]
    rcases (atom_nn hn X (X i)).eq_or_lt with hz|hp
    · simp [← hz]
    exact (div_le_one hp).mpr (atom_split hn hs X Y (X i) s)
  · intro j hj
    unfold conditional
    rw [hj]

lemma conditional_ge (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1) (X : I → U) (Y : I → V) (i) :
    P i ≤ conditional P Y X i := by
  rcases (hn i).eq_or_lt with hz|hp
  · rw [← hz]
    exact (conditional_cost hn hs.summable X Y).1 i
  have hu : atomMass P X (X i) ≤ 1 :=
    hasSum_le (fun j => by split <;> first | exact le_rfl | exact hn j) (atom_sum hs.summable X _) hs
  exact (le_div_iff₀ (hp.trans_le (atom_ge hn hs.summable X i))).mpr
    ((mul_le_of_le_one_right hp.le hu).trans (atom_ge hn hs.summable (fun j => (X j,Y j)) i))

lemma conditional_sum (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * log (P i))) (X : I → U) (Y : I → V) :
    HasSum (fun i => -P i * log (conditional P Y X i)) (condEntropy P Y X) := by
  apply Summable.hasSum
  have h := conditional_cost hn hs.summable X Y
  refine he.of_nonneg_of_le (fun i => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hn i))
    (log_nonpos (h.1 i) (h.le_one i))) ?_
  intro i
  rcases (hn i).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonpos_left (log_le_log hp (conditional_ge hn hs X Y i))
    (neg_nonpos.mpr hp.le)

end Corners.Coding
