module

public import Shannon.LowerBounds
public import Shannon.CapLast
public import Shannon.CapFour
public import Shannon.SunRecord

@[expose] public section

/-!
# Closing the comparison between the rank fraction and rare-letter price

The sunflower bound gives the starting capset estimate directly by
the seven-coordinate transfer inequality.
-/
namespace Shannon.CapFull
open Tensor Target Flags Layer.Active
attribute [local instance] Shannon.Flags.wordModule

theorem rates_of_context (sun : 1.5833 ≤ capacity S2) (V : Global cap) {h x : ℝ → ℝ}
    (m : MinProfile (Binary.s V) h x) (hi : capacity C3 ≤ 2.24222)
    (ctx : ∀ (ι : Type) [Fintype ι], Ctx V (ι → F)) :
    ∃ k η, k ∈ Set.Icc (0.0956:ℝ) 0.25 ∧ η ∈ Set.Icc (0.35:ℝ) 1 ∧
      CapShell.Layers V η ∧ Rare k η h ∧ (tailA:ℝ)*v9 V k + ↑tailB ≤ η := by
  obtain ⟨hl,hu⟩ := best_box V hi sun
  have layers : CapShell.Layers V (best V) := best_layers V (by linarith)
  have lo : 2.23828 ≤ capacity C3 := by
    apply (show Odd (7 : ℕ) by decide).pow_le_pow.mp
    exact le_trans (by norm_num) (transfer 1.5833 (by norm_num) sun)
  obtain ⟨k,gg,rare⟩ := gain_exists m hl lo hi layers
  exact ⟨k,best V,gg.box,⟨by linarith,by linarith⟩,layers,rare,
    tail_control hi (four_box gg) (fun ι _ => four gg (ctx ι))⟩

end Shannon.CapFull
