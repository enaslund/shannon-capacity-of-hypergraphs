module

public import Shannon.PointFrame
public import Shannon.PointHyperplane

@[expose] public section

/-!
# Two squares of the binary point system

The first square omits the origin. The second keeps it, using one
additional ordered pair inside each of the two outside branches.
-/

noncomputable section
namespace Shannon.Target.Points

open Tensor FiniteTree Cells

variable (V : Global cap)

private lemma root {R : Frame Cells.Cell} (hR : R.crossing = crossing)
    {l r : List ℕ} {b c : ℝ} (h₀ : Bound V R [0] 16)
    (h₁ : Bound V R l b) (h₂ : Bound V R [100] 4) (h₃ : Bound V R [110] 4)
    (h₄ : Bound V R r c) (hs : Fits crossing ordered ![[0],l])
    (hk : Fits crossing ternary ![[100],[110],r])
    (hf : Fits crossing ordered ![[0] ++ l,[100,110] ++ r]) :
    S V (S V 16 b) (K V 4 4 c) ≤ V.val R.host := by
  have hL : Bound V R ([0] ++ l) (S V 16 b) :=
    two_node ordered (by norm_num : (0:ℝ) < 16) (hR.symm ▸ hs) h₀ h₁
  have hK : Bound V R ([100,110] ++ r) (K V 4 4 c) :=
    three_node ternary (by norm_num : (0:ℝ) < 4) (hR.symm ▸ hk) h₂ h₃ h₄
  have ha : 0 < S V 16 b := (by norm_num : (0:ℝ) < 16).trans_le
    (ordered.lower V ![16,b] 0)
  exact finish (two_node ordered ha (hR.symm ▸ hf) hL hK)

set_option maxHeartbeats 2000000

theorem square_zero :
    S V (S V 16 12) (K V 4 4 2) ≤ price V 3 0 ^ 2 := by
  have h₀ := unit_zero V 0 16 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₁ := unit_zero V 10 12 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₂ := unit_zero V 100 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₃ := unit_zero V 110 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₄ := unit_zero V 120 2 (by decide) (by unfold origin; decide) (by decide +kernel)
  norm_num at h₀ h₁ h₂ h₃ h₄
  exact (root V rfl h₀ h₁ h₂ h₃ h₄
    (by unfold Fits ordered S2; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits ordered S2; decide +kernel)).trans_eq (host_price V 0)

private theorem scale_four (t : ℝ) : S V 4 (4*t) = 4*S V 1 t := by
  have he : (fun i => (4:ℝ) * ![1,t] i) = ![4,4*t] := by
    funext i
    fin_cases i <;> simp
  simpa only [S,he] using ordered.scale V ![1,t] (by norm_num : (0:ℝ) ≤ 4)

private theorem square_pos {t : ℝ} (ht : 0 < t) :
    S V (S V 16 (8+4*S V 1 t)) (K V 4 4 (S V 1 t)) ≤ price V 3 t ^ 2 := by
  have h₀ := unit_pos V ht 0 16 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₁ := unit_pos V ht 10 8 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₂ := unit_pos V ht 12 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₃ := orig_pos V ht 13 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₄ := unit_pos V ht 100 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₅ := unit_pos V ht 110 4 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₆ := unit_pos V ht 120 1 (by decide) (by unfold origin; decide) (by decide +kernel)
  have h₇ := orig_pos V ht 121 1 (by decide) (by unfold origin; decide) (by decide +kernel)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hL : Bound V (positiveFrame ht) [12,13] (S V 4 (4*t)) :=
    two_node ordered (by norm_num : (0:ℝ) < 4)
      (show Fits crossing ordered ![[12],[13]] by unfold Fits ordered S2; decide) h₂ h₃
  rw [scale_four] at hL
  have hA := sum_node (by norm_num : (0:ℝ) < 8)
    (show 0 ≤ 4*S V 1 t from mul_nonneg (by norm_num) (ordered.nonneg V _))
    (show Fits crossing Seven.sumModel ![[10],[12,13]] by unfold Fits Seven.sumModel; decide)
    h₁ hL
  have hR : Bound V (positiveFrame ht) [120,121] (S V 1 t) :=
    two_node ordered zero_lt_one
      (show Fits crossing ordered ![[120],[121]] by unfold Fits ordered S2; decide) h₆ h₇
  exact (root V rfl h₀ hA h₄ h₅ hR
    (by unfold Fits ordered S2; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits ordered S2; decide +kernel)).trans_eq (host_price V t)

theorem square {t : ℝ} (ht : 0 ≤ t) :
    S V (S V 16 (8+4*S V 1 t)) (K V 4 4 (S V 1 t)) ≤ price V 3 t ^ 2 := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    have h₀ : S V 1 0 = 1 := by
      refine le_antisymm ?_ (ordered.lower V ![1,0] 0)
      simpa [S,Fin.sum_univ_succ] using
        ordered.upper V (w := ![1,0]) (by intro i; fin_cases i <;> norm_num)
    rw [h₀,show (8:ℝ)+4*1 = 12 by norm_num]
    have hk : K V 4 4 1 ≤ K V 4 4 2 := by
      apply ternary.mono V <;> intro i <;> fin_cases i <;> norm_num
    exact (S_mono V _ (ordered.nonneg V _) (ternary.nonneg V _) (ternary.nonneg V _)
      hk).trans (square_zero V)
  exact square_pos V hp

end Shannon.Target.Points
end
