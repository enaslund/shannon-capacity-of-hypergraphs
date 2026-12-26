module

public import Shannon.PointSquares

@[expose] public section

/-!
# The 39-cell Fano square for the missing origin

Add the unused cell (3,7) as a singleton above the ternary branch.
The crossing check runs on the actual binary points, including repetitions.
-/
namespace Shannon.Target.Points.Cells
open Tensor FiniteTree

set_option maxHeartbeats 6000000

noncomputable def extraFrame : Frame Cell := frame extra_ok (by unfold Mass origin; decide +kernel)
  (by decide +kernel) (le_refl (0:ℝ)) (by
    have h : ∀ r ∈ extra, ¬origin r.1 := by unfold origin; decide +kernel
    exact fun _ hi he => (h _ hi he).elim)

private lemma extra_unit (V : Global cap) (i n : ℕ) (hn : 0 < n)
    (hi : ¬origin i) (h : (i,n) ∈ extra.map (fun r => (r.1,r.2.length))) :
    Bound V extraFrame [i] n := by
  have he := leaf V extraFrame i n hn h
  change Bound V extraFrame [i] (n * unitCost 0 i) at he
  unfold origin at hi
  rwa [unitCost,ite_eq_right hi,mul_one] at he

theorem extra_square (V : Global cap) :
    S V (S V 16 12) (S V (K V 4 4 2) 1) ≤ price V 3 0 ^ 2 := by
  have h₀ := extra_unit V 0 16 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₁ := extra_unit V 10 12 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₂ := extra_unit V 100 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₃ := extra_unit V 110 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₄ := extra_unit V 120 2 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₅ := extra_unit V 130 1 (by decide) (by unfold origin; decide) (by decide +kernel)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  have l : Bound V extraFrame [0,10] (S V 16 12) :=
    two_node ordered (by norm_num : (0:ℝ) < 16)
      (by unfold Fits ordered S2; decide +kernel) h₀ h₁
  have c : Bound V extraFrame [100,110,120] (K V 4 4 2) :=
    three_node ternary (by norm_num : (0:ℝ) < 4)
      (by unfold Fits ternary C3; decide +kernel) h₂ h₃ h₄
  have p : 0 < K V 4 4 2 := (by norm_num : (0:ℝ) < 4).trans_le
    (ternary.lower V ![4,4,2] 0)
  have r : Bound V extraFrame [100,110,120,130] (S V (K V 4 4 2) 1) :=
    two_node ordered p (by unfold Fits ordered S2; decide +kernel) c h₅
  have a : 0 < S V 16 12 := (by norm_num : (0:ℝ) < 16).trans_le (ordered.lower V ![16,12] 0)
  exact (finish (two_node ordered a (by unfold Fits ordered S2; decide +kernel) l r)).trans_eq
    (host_price V 0)

end Shannon.Target.Points.Cells
