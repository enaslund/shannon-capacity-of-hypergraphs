module

public import F5Lines.Capacity

/-!
# Changing letter weights

The same valuation is used for all reweightings. In one coordinate
split a weight into two terms, then move that coordinate into the
auxiliary factor. Induction gives subadditivity in the weights.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

/-- Weights are truncated at zero so the type does not depend on sign proofs. -/
def Box.weigh (G : Box) (u : G.A → ℝ) : Box :=
  ⟨G.A, G.rel, G.diag, fun i => max (u i) 0, fun _ => le_max_right ..⟩

namespace Price
variable (V : Price) {a b : ℝ} {G : Box} {u w : G.A → ℝ}

theorem weigh_le (h : ∀ i, u i ≤ w i) : V.v (G.weigh u) ≤ V.v (G.weigh w) :=
  V.mono ⟨id, fun _ => id, fun i => max_le_max (h i) le_rfl⟩

theorem scale_le (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, a * u i ≤ b * w i) :
    a * V.v (G.weigh u) ≤ b * V.v (G.weigh w) := by
  rw [← V.point_eq a ha, ← V.point_eq b hb, ← V.prod, ← V.prod]
  apply V.mono
  refine ⟨id, fun _ => id, fun i => ?_⟩
  change a * max (u i.2) 0 ≤ b * max (w i.2) 0
  rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ hb, mul_zero, mul_zero]
  exact max_le_max (h _) le_rfl

theorem scale (ha : 0 ≤ a) (h : ∀ i, u i = a * w i) :
    V.v (G.weigh u) = a * V.v (G.weigh w) := by
  apply le_antisymm
  · simpa using V.scale_le (G := G) (u := u) (w := w) zero_le_one ha
      (fun i => by rw [one_mul, h])
  · simpa using V.scale_le (G := G) (u := w) (w := u) ha zero_le_one
      (fun i => by rw [one_mul, h])

theorem subadd {v : G.A → ℝ} (h : ∀ i, u i ≤ w i + v i) :
    V.v (G.weigh u) ≤ V.v (G.weigh w) + V.v (G.weigh v) := by
  let X := G.weigh u
  let Y := G.weigh w
  let Z := G.weigh v
  let a := V.v Y + V.v Z
  have ha : 0 ≤ a := add_nonneg (V.nn _) (V.nn _)
  apply V.optimal X _ ha
  intro n
  induction n with
  | zero =>
    intro H
    simpa only [pow_zero] using V.test X 0 H
  | succ n ih =>
    intro H
    let f := (Map.head (fun _ : Fin (n+1) => X)).trans (Map.swap X (X.power n))
    apply ((f.prod (.refl H)).trans (Map.assoc _ _ _)).fits
    intro ι _ c hc
    have h₁ := ih (Y ⊗₅ H) ι c hc
    have h₂ := ih (Z ⊗₅ H) ι c hc
    rw [V.prod] at h₁ h₂
    rw [pow_succ, mul_assoc, show a * V.v H = V.v Y * V.v H + V.v Z * V.v H from add_mul ..,
      mul_add]
    refine le_trans ?_ (add_le_add h₁ h₂)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    let x : G.A := (c i).2.1
    change (X.power n).wt _ * (X.wt x * H.wt _) ≤
      (X.power n).wt _ * (Y.wt x * H.wt _) + (X.power n).wt _ * (Z.wt x * H.wt _)
    rw [← mul_add, ← add_mul]
    apply mul_le_mul_of_nonneg_left _ ((X.power n).nn _)
    apply mul_le_mul_of_nonneg_right _ (H.nn _)
    exact max_le ((h x).trans (add_le_add (le_max_left ..) (le_max_left ..)))
      (add_nonneg (Y.nn x) (Z.nn x))

end Price
end Shannon.Lines
