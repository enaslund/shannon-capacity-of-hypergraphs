module

public import Shannon.Start
public import Shannon.Charge

@[expose] public section

/-!
# Complete tree inequalities with six- and seven-coordinate seeds

The schedule evaluation charges every binary factor outside the seed.
Closing a row subtracts the cost of the seed itself. A failed schedule
returns the identically zero inequality.
-/

namespace Shannon.Ledger

open Tensor (Global Graph)
open Schedule

variable {τ : Graph} {V : Global τ} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def close (result : Option Expr) (payment : Expr) : Expr :=
  match result with
  | some e => add e (scale (-1) payment)
  | none => []

def bRow (f : ℕ → Factor) (t base : Factor) (q r : ℕ) (p : Program) : Expr :=
  close (charge (fromSix base.ratio (fun j => (f j).ratio) q r) f t p)
    (scale 6 base.cost)

def nRow (f : ℕ → Factor) (t : Factor) (base : ℕ → Factor) (tape : Array ℕ)
    (p : Program) : Expr :=
  close (charge (fromSeven (fun j => (base j).ratio) tape) f t p) (cost base 7)

private theorem close_le {α : Type} [Fintype α] [Nonempty α]
    (G : Good V h x φ) {B : Base α} {i : α} {v : ℕ → ℝ} {I : Seed}
    (R : Ready V φ B i v I) {f : ℕ → Factor} (F : ∀ j, Priced V φ (f j) (v j))
    {t : Factor} {u : ℝ} (U : Priced V φ t u) (p : Program)
    {y : ℝ} {payment : Expr} (hprice : B.M.price V B.w ≤ y)
    (hpay : rightBound y ≤ value φ payment) :
    value φ (close (charge I f t p) payment) ≤ 0 := by
  unfold close
  split
  next e ok =>
    have hp := (R.wt i).trans_le (B.M.lower V B.w i)
    have hh : rightBound (B.M.price V B.w) ≤ rightBound y :=
      div_le_div_of_nonneg_right (Real.log_le_log hp hprice) (Real.log_pos (by norm_num)).le
    rw [value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact sub_nonpos.mpr ((charge_le G R F U ok).trans (hh.trans hpay))
  next => simp [value]

theorem bRow_le (G : Good V h x φ) {f : ℕ → Factor}
    (F : ∀ j, ∃ w, Priced V φ (f j) w) {t base : Factor}
    (T : ∃ w, Priced V φ t w) (B : ∃ w, Priced V φ base w)
    (q r : ℕ) (p : Program) : value φ (bRow f t base q r p) ≤ 0 := by
  choose v hv using F
  obtain ⟨u,hu⟩ := T
  obtain ⟨w,hw⟩ := B
  have R := readySix G (f := fun j => (f j).ratio) (fun j => (hv j).1) hw.1 q r
  refine close_le G R hv hu p (seedSix V w hw.1.1) ?_
  rw [value_scale,Rat.cast_ofNat,rightBound,Real.log_pow,Nat.cast_ofNat,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw.2 (by norm_num)

theorem nRow_le (G : Good V h x φ) {f : ℕ → Factor}
    (F : ∀ j, ∃ w, Priced V φ (f j) w) {t : Factor} {base : ℕ → Factor}
    (T : ∃ w, Priced V φ t w) (B : ∀ j, ∃ w, Priced V φ (base j) w)
    (tape : Array ℕ) (p : Program) : value φ (nRow f t base tape p) ≤ 0 := by
  choose v hv using F
  choose w hw using B
  obtain ⟨u,hu⟩ := T
  have R := readySeven G v (f := fun j => (base j).ratio) (fun j => (hw j).1) tape
  have hh := (seedSeven V w (fun j => (hw j).1.1)).2.2.2
  exact close_le G R hv hu p hh (cost_le hw 7)

end Shannon.Ledger
