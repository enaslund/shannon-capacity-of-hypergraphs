module

public import Shannon.ReserveTable
import Mathlib.Tactic.Eval
meta import Shannon.ReserveTable

@[expose] public section

namespace Shannon.Row.Plane
open Ledger

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def splitTable : Table := Table.ofData 400 (by decide)
  (eval% Table.data 400 (by decide) (s₂.candidate true false))

lemma split_table_valid : splitTable.Valid := Table.valid (by decide +kernel)

lemma split_bound [regime : Policy] {V : Prices} (hv : Available V true)
    {x : ℝ} (hx : -0.5 ≤ x) :
    splitTable.spline.val x ≤ testPrice V backing false x :=
  lower hv s_first s_second rfl (by decide +kernel) hx

def singleTable : Table := Table.ofData 400 (by decide)
  (eval% Table.data 400 (by decide) (j₂.candidate false false))

lemma single_table_valid : singleTable.Valid := Table.valid (by decide +kernel)

lemma single_bound [regime : Policy] {V : Prices} (hv : Available V false)
    {x : ℝ} (hx : -0.5 ≤ x) :
    singleTable.spline.val x ≤ testPrice V backing false x :=
  lower hv j_first j_second rfl (by decide +kernel) hx

def pairedTable : Table := Table.ofData 400 (by decide)
  (eval% Table.data 400 (by decide) (t₂.candidate false true))

lemma paired_bound [regime : Policy] {V : Prices} (hv : Available V false)
    {x : ℝ} (hx : -0.5 ≤ x) :
    pairedTable.spline.val x ≤ testPrice V backing true x :=
  lower hv t_first t_second rfl (by decide +kernel) hx

end Shannon.Row.Plane
