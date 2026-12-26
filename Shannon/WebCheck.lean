module

public import Shannon.WebFive
public import Shannon.WebSchedules

@[expose] public section

/-!
# Conditional capset reduction for the extended ledger

The physical schedules, signed projections and rank-five estimate
are all proved at the same prices. Only numerical evaluation remains.
-/
namespace Shannon.Web

/-- Every section of the extended ledger uses the same prices. -/
def bits (w : List Ledger.Row) : ℚ := CapLedger.bits (decode w)

open Tensor (Global)
open Target Flags Layer.Active
attribute [local instance] Shannon.Flags.wordModule

private theorem verified (sun : 1.5833 ≤ capacity S2) (hi : capacity C3 ≤ 2.242214)
    {V : Global cap} {h x : ℝ → ℝ} (mh : MinProfile (Binary.s V) h x)
    {k : ℝ} (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25)
    (hs : supports (CapFull.best V) k h) (ht : Tested V k) (core : List Ledger.Row) :
    ∀ r ∈ decode core, r.cost h x (rightBound (capacity C3)) (Model.prices V k) ≤ 0 := by
  have rank : Model.RankFive V k :=
    ⟨Model.rank_box hk, fun ι _ => Model.five ⟨hk,ht⟩ (Layer.Active.context V (ι → F))⟩
  have hk' : k ∈ Set.Icc (0.0956:ℝ) 0.25 := ⟨by linarith [hk.1],hk.2⟩
  rw [decode_eq]
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  unfold paid
  dsimp only
  apply CapLedger.scaled _ _ _ _ _ (by positivity)
  split
  · exact Model.settle_ok hk _ _
  split
  · exact basic V k _ sun hi mh hk' hs (Model.seed V k rank) (Model.formulas V k) _
  split
  · exact Model.schedule_ok mh hk _
  · exact Model.crown_ok mh hk _

/-- All signed-product inequalities follow from the instructions themselves. -/
theorem bits_le (sun : 1.5833 ≤ capacity S2)
    (lower : 2.24221200302626536194525780435111 < capacity C3)
    (hi : capacity C3 ≤ 2.242214) (w : List Ledger.Row) :
    (bits w : ℝ) ≤ rightBound (capacity C3) := by
  obtain ⟨V⟩ := Tensor.global_exists cap
  obtain ⟨h,x,mh⟩ := (bounds V).exists_minProfile
  have pi := mh.inequalities (bounds V)
  rw [section_one] at mh
  have he := (CapFull.best_box V (by linarith) sun).1
  obtain ⟨k,hk,hs,ht⟩ := simultaneous lower mh he hi (CapFull.best_layers V (by linarith))
  have hk' : k ∈ Set.Icc (0.0956:ℝ) 0.25 := ⟨by linarith [hk.1],hk.2⟩
  exact CapLedger.sound h x _ _ (decode w) pi
    (div_nonneg (Real.log_nonneg (one_le_capacity C3_diag)) (Real.log_pos (by norm_num)).le)
    (prices_ok V k _ sun hi hk' (Model.logs_box hk)) (verified sun hi mh hk hs ht w)

end Shannon.Web
