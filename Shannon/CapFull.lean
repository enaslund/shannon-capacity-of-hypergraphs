module

public import Shannon.CapFullSound

@[expose] public section

/-!
# The full capset bound from the common rank and slope estimates

All scalar prices are functions of the same valuation and slope. The
geometric estimates enter only through existence of the returned
fraction and slope on the nontrivial side of the numerical dichotomy.
-/
namespace Shannon
open Target CapFull

def capsetBits (w : List Ledger.Row) : ℚ := CapLedger.bits (decode w)

theorem capset_of_rates (w : List Ledger.Row) (hi : capacity C3 ≤ 2.24222)
    (rates : ∀ (V : Tensor.Global cap) {h x : ℝ → ℝ},
      MinProfile (Binary.s V) h x → capacity C3 ≤ 2.24222 →
      ∃ k η, k ∈ Set.Icc 0.0956 0.25 ∧ η ∈ Set.Icc 0.35 1 ∧
        CapShell.Layers V η ∧ Rare k η h ∧ (tailA:ℝ)*v9 V k + (tailB:ℝ) ≤ η) :
    (capsetBits w : ℝ) ≤ rightBound (capacity C3) := by
  obtain ⟨V⟩ := Tensor.global_exists cap
  obtain ⟨h,x,mh⟩ := (bounds V).exists_minProfile
  have pi := mh.inequalities (bounds V)
  rw [section_one] at mh
  obtain ⟨k,η,hk,he,L,hr,ht⟩ := rates V mh hi
  exact CapLedger.sound h x _ _ (decode w) pi
    (div_nonneg (Real.log_nonneg (one_le_capacity C3_diag)) (Real.log_pos (by norm_num)).le)
    (price_bounds V hk he hi) (rows_ok V mh hk he hi L hr ht w)

end Shannon
