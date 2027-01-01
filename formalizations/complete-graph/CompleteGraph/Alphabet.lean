module

public import CompleteGraph.Weighted
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Vertex weights on the complete hypergraph

At least one positive weight is needed to use a valuation. We give the
zero vector capacity zero explicitly. Permuting the letters does not
change the capacity, so statements in terms of sorted weights also
apply to unordered alphabets.
-/

noncomputable section
namespace Shannon.Complete
open Tensor

variable {n : ℕ}

def alphabet (w : Fin n → ℝ) (h : ∃ i, 0 < w i) : Graph :=
  ⟨⟨Fin n,K n,diag,fun i => (w i).toNNReal⟩,h.choose,Real.toNNReal_pos.mpr h.choose_spec⟩

open Classical in
def kWeighted (w : Fin n → ℝ) : ℝ :=
  if h : ∃ i, 0 < w i then theta (alphabet w h) else 0

theorem weighted_eq {w : Fin n → ℝ} (h : ∃ i, 0 < w i) :
    kWeighted w = theta (alphabet w h) := by simp [kWeighted,h]

theorem weighted_zero {w : Fin n → ℝ} (h : ¬ ∃ i, 0 < w i) :
    kWeighted w = 0 := by simp [kWeighted,h]

theorem weighted_nn (w : Fin n → ℝ) : 0 ≤ kWeighted w := by
  unfold kWeighted
  split
  · exact (theta_pos _).le
  · exact le_rfl

theorem weighted_one (n : ℕ) [NeZero n] :
    kWeighted (fun _ : Fin n => 1) = k n := by
  have h : ∃ _ : Fin n, (0:ℝ) < 1 := ⟨0,zero_lt_one⟩
  rw [weighted_eq h]
  exact (global_exists (alphabet _ h)).some.exact_unweighted
    (fun _ => by simp [alphabet])

theorem weighted_le_of_bound {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 0 < s)
    (h : ∀ (m : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (v : ι → Fin m → Fin n),
      IsCode (K n) v → ∑ i, ∏ j, w (v i j) ≤ s^m) : kWeighted w ≤ s := by
  by_cases hc : ∃ i, 0 < w i
  · rw [weighted_eq hc]
    apply theta_le_of_bound _ hs
    intro m hm ι f v hv
    change ι → Fin m → Fin n at v
    change (∑ i, ∏ j, ((w (v i j)).toNNReal : ℝ)) ≤ _
    simp_rw [Real.coe_toNNReal _ (hw _)]
    exact h m hm ι v hv
  · rw [weighted_zero hc]; exact hs.le

private theorem rename_le (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    kWeighted (w ∘ σ) ≤ kWeighted w := by
  by_cases h : ∃ i, 0 < (w ∘ σ) i
  · have g : ∃ i, 0 < w i := ⟨σ h.choose,h.choose_spec⟩
    rw [weighted_eq h,weighted_eq g]
    let V := (global_exists (alphabet w g)).some
    refine (theta_le V _).trans (V.transport _ (alphabet w g) ?_)
    refine ⟨σ,?_,fun _ => rfl⟩
    intro x y z r
    change Fin n at x y z
    change K n x y z
    change K n (σ x) (σ y) (σ z) at r
    simpa [K] using r
  · rw [weighted_zero h]; exact weighted_nn w

theorem weighted_perm (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    kWeighted (w ∘ σ) = kWeighted w := by
  refine le_antisymm (rename_le w σ) ?_
  simpa [Function.comp_def] using rename_le (w ∘ σ) σ.symm

def orderedWeights (w : Fin n → ℝ) := w ∘ Tuple.sort w

theorem ordered_mono (w : Fin n → ℝ) : Monotone (orderedWeights w) := Tuple.monotone_sort w
theorem weighted_sorted (w : Fin n → ℝ) : kWeighted (orderedWeights w) = kWeighted w :=
  weighted_perm _ _

end Shannon.Complete
