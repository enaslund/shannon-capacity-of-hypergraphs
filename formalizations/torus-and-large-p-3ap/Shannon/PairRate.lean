module

public import Shannon.Trial
import Mathlib.Tactic.Eval
meta import Shannon.PricesReady

@[expose] public section

/-! # Normalizing the payment for two simultaneous lifts -/

namespace Shannon
open Set

namespace Table
variable {T U : Table}

def twiceLe (T U : Table) := decide (T.n = U.n) &&
  scan (fun i => decide (2*T.w i ≤ U.w i)) (T.n+1)

lemma twice_bound (h : T.twiceLe U) {x : ℝ} (hx : -0.5 ≤ x) :
    2*T.spline.val x ≤ U.spline.val x := by
  simp only [twiceLe,Bool.and_eq_true,decide_eq_true_eq,scan_iff] at h
  have hn : T.spline.n = U.spline.n := h.1
  have hb (i) (hi : i ≤ T.spline.n) : 2*T.spline.v i ≤ U.spline.v i := by
    change 2*num (T.w i) ≤ num (U.w i)
    rw [num,num,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2 i (Nat.lt_succ_of_le hi)) (by norm_num)
  rcases le_total 0.5 x with a|a
  · rw [T.spline.right a,U.spline.right a,←hn]; exact hb _ le_rfl
  obtain ⟨i,hi,t,ht,hx⟩ := T.spline.segment ⟨hx,a⟩
  rw [hx,T.spline.piece hi ht,hn,U.spline.piece (hn ▸ hi) ht,←blend_mul]
  exact blend_le ht (hb _ hi.le) (hb _ hi)

end Table

namespace Row.Plane

def twoTable : Table := Table.ofData 400 (by decide)
  (eval% Table.data 400 (by decide) fun i => pairedTable.w i / 2)

def together : Instrument := ⟨twoTable,Exact.natural 500 / 1000,2⟩

set_option maxHeartbeats 0
set_option maxRecDepth 100000

lemma together_good : together.Good := by
  refine ⟨Table.smooth (Table.valid (by decide +kernel)) (by decide +kernel),?_,?_⟩
  · have h : twoTable.w 400 ≤ 1000000000 := by decide +kernel
    change (twoTable.w 400:ℝ)/1000000000 ≤ 1
    rw [div_le_one (by norm_num)]
    exact_mod_cast h
  change 0 ≤ (2:Exact).real; norm_num

lemma together_bound [regime : Policy] {V : Prices} (hv : Ledger.Available V false)
    {x : ℝ} (hx : -0.5 ≤ x) :
    together.val x ≤ testPrice V backing true x := by
  have h : twoTable.twiceLe pairedTable := by decide +kernel
  rw [Instrument.val,show together.scale.real = 2 by norm_num [together]]
  exact (Table.twice_bound h hx).trans (paired_bound hv hx)

end Row.Plane
end Shannon
