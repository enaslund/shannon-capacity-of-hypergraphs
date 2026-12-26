module

public import Shannon.ActiveLayer
public import Shannon.Edge
public import Shannon.CapShell

@[expose] public section

/-!
# A starting point for the prescribed row

Use the signed edge at each of the first nine dimensions. Already this
gives a rank fraction of 0.350437, so the gain estimate can be initialized
without the numerical certificate for the earlier capset bound.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor Target

private def lower : ℕ → ℝ
  | 0 => (2 + 0.5833 + 0.87127)/8
  | n+1 =>
    let x : ℝ := 1/2^(n+2)
    (1-x)*(1+x/2)*lower n + (1-x)*x^2/2*0.87127 + x^3/2

private lemma lower_valid (V : Global cap) (hi : capacity C3 ≤ 2.24222) (n : ℕ) :
    0 ≤ Layer.activePrice V 0.5833 (n+1) ∧ lower n ≤ Layer.activePrice V 0.5833 (n+1) := by
  induction n with
  | zero =>
    norm_num only [Nat.zero_add,Layer.activePrice,lower]
    have e := signed_edge V hi (by norm_num : (0:ℝ) ≤ 12)
      (by norm_num : (0:ℝ) ≤ 24+12*0.5833)
    constructor <;> linarith
  | succ n ih =>
    let x : ℝ := 1/2^(n+2)
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : 0 ≤ 1-x := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
    have hy : 0 ≤ (1-x)*(1+x/2) := by positivity
    have h₁ := signed_edge V hi (show 0 ≤ (1-x)*x^2/2 by positivity)
      (mul_nonneg hy ih.1)
    have h₂ := mul_le_mul_of_nonneg_left ih.2 hy
    rw [Layer.activePrice,lower]
    unfold x at h₁ h₂ hx
    constructor <;> linarith only [h₁,h₂,show 0 ≤ (1/2^(n+2):ℝ)^3 by positivity,
      show 0 ≤ (1/2^(n+2):ℝ)^2*(1-1/2^(n+2)) by exact mul_nonneg (sq_nonneg _) hx',
      mul_nonneg hy ih.1]

theorem initial_layers (V : Global cap) (hi : capacity C3 ≤ 2.24222)
    (sun : 1.5833 ≤ capacity S2) : CapShell.Layers V 0.350437 := by
  obtain ⟨q,hq,_,_,hp⟩ := Layer.point V sun
  have h := (lower_valid V hi 8).2
  have hn : (0.350437:ℝ) ≤ (1-1/2^(9+1))*lower 8 := by norm_num [lower]
  intro n r hr
  exact Layer.prescribed V (by norm_num : (0:ℝ) ≤ 0.5833) (hp _ hq) 9
    (by decide) (by norm_num) (by norm_num)
    (hn.trans (mul_le_mul_of_nonneg_left h (by norm_num))) r hr

end Shannon.CapFull
