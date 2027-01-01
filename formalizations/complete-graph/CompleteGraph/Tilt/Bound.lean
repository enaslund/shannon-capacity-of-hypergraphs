module

public import CompleteGraph.Tilt.Run

@[expose] public section

/-!
# Extracting a whole interval of binary estimates

After subtracting the indicated coefficients of log t and log S(t,1)
we use the same uniform bound on the other logarithms as in FlowerLedger.
The remaining error includes the discrepancies in these two columns.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Real Flower.Wide Flower.Stream

def residual (z : Bill) : Columns :=
  (z.main.add (Columns.item 3 (10^18))).add
    (Columns.item 7 380619064851924807).neg

def enough (z : Bill) : Bool :=
  let r := residual z
  decide (z.aux.bound < radix ∧ z.aux.credit = z.aux.debit ∧ r.bound < radix ∧
    z.loss + precision * (461389690992900000 + radius * residue r) ≤ z.gain)

/-- The constants here are exact rationals. -/
def Estimate : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
    0.4613896909929 + 0.380619064851924807 * log t ≤ log (F t)

theorem close {b : Book} {z : Bill} (p : Proved b z) (e : enough z = true) :
    Estimate := by
  intro t ht hu
  let V := (global_exists (Binary.sun t)).some
  let M := Frame.make b V ht hu
  obtain ⟨a,h,d,score⟩ := of_decide_eq_true e
  obtain ⟨u,w,m,n,bill⟩ := p M rfl M.delta.saved (fun _ _ => rfl)
  rw [n.cancel a h,add_zero,mul_zero] at bill
  have hv : M.delta.price 3 = log (F t) := by rw [F_exact]; rfl
  have ht' : M.delta.price 7 = log t := rfl
  have f := m.add (Columns.value_item (by decide +kernel : 3 < columns) (10^18))
  have g := f.add (Columns.value_item (by decide +kernel : 7 < columns) 380619064851924807).neg
  have k := g.residue_bound M.bounded d
  rw [ht',hv] at k
  have sc : (z.loss:ℝ) + precision * (461389690992900000 + radius * (residue (residual z):ℝ))
      ≤ z.gain := by exact_mod_cast score
  change -((radius:ℝ)*(residue (residual z):ℝ)) ≤ _ at k
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at k
  apply le_of_mul_le_mul_left _ precision_pos
  linarith only [mul_le_mul_of_nonneg_left k precision_pos.le,sc,bill]

end Shannon.Complete.Tilt
