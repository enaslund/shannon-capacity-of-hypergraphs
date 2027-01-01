module

public import CompleteGraph.Basic

@[expose] public section

/-!
# Small rational intervals for exp

Evaluate the Taylor polynomial at x/4 in fixed point. The 24 integer
divisions lose at most 24 units in total, and the analytic tail loses
at most one more. Taking fourth powers gives the interval at x.
-/

namespace Shannon.Complete.Arms.Numeric
open Finset Real

def scale : ℕ := 10^17
def precision : ℕ := 10^20
def den : ℕ := precision ^ 4

def partialSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => partialSum x i + precision * x^i / ((4*scale)^i * i.factorial)

def lo (x : ℕ) := partialSum x 24 ^ 4
def hi (x : ℕ) := (partialSum x 24 + 25) ^ 4

noncomputable def asReal (x : ℕ) : ℝ := (x:ℝ) / scale

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem precision_pos : 0 < (precision:ℝ) := by norm_num [precision]
theorem den_pos : 0 < (den:ℝ) := by norm_num [den,precision]

theorem partial_bounds (x n : ℕ) :
    let p := (precision:ℝ) * ∑ i ∈ range n, (asReal x / 4)^i / i.factorial
    (partialSum x n : ℝ) ≤ p ∧ p ≤ (partialSum x n : ℝ) + n := by
  induction n with
  | zero => simp [partialSum]
  | succ i ih =>
    let a := precision * x^i
    let b := (4*scale)^i * i.factorial
    have hb : 0 < b :=
      Nat.mul_pos (pow_pos (by decide : 0 < 4*scale) _) (Nat.factorial_pos i)
    have low : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := Nat.cast_div_le
    have high : (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hb),add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le
    have step : (precision:ℝ) * ((asReal x / 4)^i / i.factorial) = (a:ℝ)/b := by
      simp only [a,b,asReal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_pow]
      ring
    dsimp only at ih ⊢
    rw [sum_range_succ,mul_add,step,partialSum,Nat.cast_add,Nat.cast_succ]
    change (partialSum x i:ℝ) + ((a/b:ℕ):ℝ) ≤ _ ∧ _ ≤ (partialSum x i:ℝ) + ((a/b:ℕ):ℝ) + _
    exact ⟨add_le_add ih.1 low,by linarith only [ih.2,high]⟩

theorem exp_bounds (x : ℕ) (hx : x ≤ 4*scale) :
    (lo x:ℝ)/den ≤ exp (asReal x) ∧ exp (asReal x) ≤ (hi x:ℝ)/den := by
  let y := asReal x / 4
  have hy : 0 ≤ y := by unfold y asReal; positivity
  have h : y ≤ 1 := by
    unfold y asReal
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ scale_pos,one_mul]
    exact_mod_cast hx
  have err := Real.exp_bound' hy h (show 0 < 24 by decide)
  have R : y^24 * (24 + 1:ℝ) / ((Nat.factorial 24:ℝ) * 24) ≤ 1 / (precision:ℝ) := by
    have pow : y^24 ≤ 1 := pow_le_one₀ hy h
    have e : Nat.factorial 24 = 620448401733239439360000 := by decide +kernel
    rw [e]
    calc
      _ ≤ 1 * (24 + 1:ℝ) / ((620448401733239439360000:ℝ) * 24) := by
        push_cast
        gcongr
      _ ≤ _ := by norm_num [precision]
  obtain ⟨p,q⟩ := partial_bounds x 24
  have L : (partialSum x 24:ℝ) / precision ≤ exp y := by
    rw [div_le_iff₀ precision_pos,mul_comm]
    exact p.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hy 24) precision_pos.le)
  have H : exp y ≤ ((partialSum x 24:ℝ) + 25) / precision := by
    refine err.trans ((add_le_add le_rfl R).trans ?_)
    rw [le_div_iff₀ precision_pos,add_mul,div_mul_cancel₀ _ precision_pos.ne']
    unfold y
    norm_num only [Nat.cast_ofNat] at q
    linarith only [q]
  rw [show asReal x = (4:ℕ) * y by unfold y; push_cast; ring,exp_nat_mul]
  simp only [lo,hi,den,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,← div_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) L 4,pow_le_pow_left₀ (exp_pos _).le H 4⟩

end Shannon.Complete.Arms.Numeric
