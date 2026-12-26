module

public import Shannon.Gates

@[expose] public section

/-!
# Comparison rows

The sunflower rows use the target and the two profile inequalities.
-/

namespace Shannon.Ledger

open Tensor Target

def residual (e : Expr) (k : ℕ) : Expr := add e (scale (-1) (unit k))

private lemma value_residual (φ : ℕ → ℝ) (e : Expr) (k : ℕ) :
    value φ (residual e k) = value φ e - φ k := by
  simp only [residual,value_add,value_scale,value_unit,Rat.cast_neg,
    Rat.cast_one,neg_one_mul,sub_eq_add_neg]

/-- Tags 0, 1 and 2 encode tgt, single2 and upper2. -/
def sunCmp (tag i : ℕ) : Expr :=
  if 0 < i ∧ i < 10^12 then
    match tag with
    | 0 => residual (unit (2*i+10)) 1
    | 1 => add (scale (-1) (unit (2*i+10))) (scale (1-frac i) (unit (2*i+11)))
    | 2 => add (add (unit (2*i+10)) (scale (frac i) (unit (2*i+11))))
        (constQ (lg (10^12-i) (10^12)))
    | _ => []
  else []

theorem sunCmp_sound (V : Global (Binary.sun 1)) {h x : ℝ → ℝ}
    (M : MinProfile (Binary.s V) h x) (tag i : ℕ) :
    value (prices h x (rightBound (Binary.s V 1)) 0 0 0 0 0) (sunCmp tag i) ≤ 0 := by
  have G := good_prices M (rightBound (Binary.s V 1)) 0 0 0 0 0
  unfold sunCmp
  split
  next hi =>
    obtain ⟨a,b,c⟩ := Six.sunflower_comparisons M (freq_ok hi)
    match tag with
    | 0 =>
      simp only [value_residual,value_unit,G.hval]
      exact a
    | 1 =>
      simp only [value_add,value_scale,value_unit,Rat.cast_neg,Rat.cast_one,Rat.cast_sub,
        G.hval,G.xval,cast_frac,neg_one_mul]
      exact b
    | 2 =>
      have hole := lg_le (10^12-i) (10^12) (by omega) (by decide)
      have diff : ((10^12-i : ℕ) : ℝ) / ((10^12 : ℕ) : ℝ) = 1 - freq i := by
        rw [Nat.cast_sub hi.2.le,sub_div,div_self (by positivity)]
        norm_num [freq]
      rw [diff] at hole
      simp only [value_add,value_scale,value_unit,value_unit,G.hval,G.xval,
        cast_frac,value_constQ G.zero]
      exact (add_le_add le_rfl hole).trans c
    | _+3 => simp [value]
  simp [value]

end Shannon.Ledger
