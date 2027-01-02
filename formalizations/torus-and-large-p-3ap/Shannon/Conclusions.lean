module

public import Shannon.PriceData

@[expose] public section

/-! # The two rate comparisons -/

namespace Shannon.Row
open Set Alphabet Settings

namespace Register

def shortChecks (A : Register) (n k : ℕ) :=
  A.shortScan n k && Exact.le (A.p.c*(287/10000)) (A.p.t*A.feePay (-1/2) n)

def Rows [regime : Policy] (A : Register) (joint grow : Bool) :=
  ∃ l r, Cover A joint grow l r ∧ Cover.ends A l r

theorem trial [regime : Policy] {A : Register} {joint grow} {n k}
    (h : A.Sound) (s : Start h.params.law) (m : h.params.law.Suitable)
    (hc : A.shortChecks n k) (hr : A.Rows joint grow) : Trial A joint grow := by
  rw [shortChecks,Bool.and_eq_true] at hc
  exact ⟨h,s,h.toSound.short_bonus m hc.1 hc.2,hr⟩

end Register

namespace Profile
variable [regime : Policy] {F : Profile} {V : Prices}

theorem split_bound (a : Trial F.beginSplit false false)
    (b : Trial F.endSplit false true) (mode : regime.split) :
    0.584400 < V.val full := by
  by_contra! hu
  have hv : Plane.Ledger.Available V true := ⟨fun _ => mode,hu⟩
  have hc : 2*V.val full ≤ first.c.real := by
    norm_num [first,primary,make]; linarith
  have hh := a.first (V := V) (fun _ => mode) hc
    (fun y hy => by
      change (1:Exact).real * Plane.splitTable.spline.val y ≤ _
      simpa using Plane.split_bound hv hy.le)
    (fun y _ => by
      change (0:Exact).real * F.T.spline.val y ≤ _
      simpa using test_pos V Plane.backing true y)
  apply Trial.loop b mode hc _ (fun _ => rfl)
    (fun x => by change (0:Exact).real * F.T.spline.val x = 0; simp)
  exact hh.weaken fun _ _ => le_add_of_nonneg_right (mul_nonneg
    a.ok.params.tp.1.le a.ok.pos.le)

theorem joint_bound (a : Trial F.combined true false) : 0.583100 < V.val full := by
  by_contra! hu
  have hv : Plane.Ledger.Available V false := ⟨by simp,hu⟩
  have hc : 2*V.val full ≤ secondary.c.real := by
    norm_num [secondary,make]; linarith
  apply a.stop (V := V) _ (by change (1:Exact).real = 1; simp)
  exact a.first (by simp) hc
    (fun y hy => by
      change (1:Exact).real * Plane.singleTable.spline.val y ≤ _
      simpa using Plane.single_bound hv hy.le)
    (fun _ hy => Plane.together_bound hv hy.le)

end Profile
end Shannon.Row
