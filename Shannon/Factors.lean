module

public import Shannon.Gates

@[expose] public section

/-!
# Ratios and product costs

The ratio supplies a lower logarithmic estimate at a leaf. The cost
has the opposite direction, since it is subtracted at the root. An
interior frequency chooses a ratio where the profile minimum is attained.
-/

namespace Shannon.Ledger

open Tensor (Global Graph)
open Target (cap u z)

structure Factor where
  ratio : Expr
  cost : Expr

def Priced {T : Graph} (V : Global T) (φ : ℕ → ℝ) (f : Factor) (t : ℝ) : Prop :=
  Est φ f.ratio t ∧ rightBound (Binary.s V t) ≤ value φ f.cost

def localFactor (i : ℕ) : Factor :=
  let k := if 0 < i ∧ i < 10^12 then i else 1
  let r := unit (2*k+11)
  ⟨r,add (unit (2*k+10)) (scale (frac k) r)⟩

def sunFactor (i : ℕ) : Factor :=
  if i = 0 then ⟨[],unit 1⟩ else localFactor i

def capFactor (i : ℕ) : Factor :=
  if i = 0 then
    let minusM := scale (-1) (unit 3)
    ⟨add (unit 2) minusM,add minusM (unit 4)⟩
  else if i = 10^12 then ⟨unit 0,unit 1⟩
  else localFactor i

def cost (f : ℕ → Factor) : ℕ → Expr
  | 0 => []
  | n+1 => add (cost f n) (f n).cost

variable {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

theorem localFactor_ok (G : Good V h x φ) (i : ℕ) :
    ∃ t, Priced V φ (localFactor i) t := by
  let k := if 0 < i ∧ i < 10^12 then i else 1
  have hk : 0 < k ∧ k < 10^12 := by unfold k; split <;> omega
  refine ⟨Real.exp (x (freq k) * Real.log 2), ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · change value φ (unit (2*k+11)) ≤ _
    rw [value_unit,G.xval,rightBound,Real.log_exp,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  · change _ ≤ value φ (add (unit (2*k+10)) (scale (frac k) (unit (2*k+11))))
    rw [G.M.exact_price _ (freq_ok hk),value_add,value_scale,value_unit,value_unit,
      G.hval,G.xval,cast_frac]

theorem sunFactor_ok (V : Global (Binary.sun 1)) {h x : ℝ → ℝ}
    (M : MinProfile (Binary.s V) h x) (i : ℕ) :
    ∃ t, Priced V (prices h x (rightBound (Binary.s V 1)) 0 0 0 0 0) (sunFactor i) t := by
  unfold sunFactor
  split
  · refine ⟨1,Est.one _,?_⟩
    change _ ≤ value _ (unit 1)
    rw [value_unit]
    exact le_rfl
  exact localFactor_ok (good_prices M _ _ _ _ _ _) i

theorem capFactor_ok (V : Global cap) {h x : ℝ → ℝ} (M : MinProfile (Binary.s V) h x)
    (i : ℕ) (a b : ℝ) :
    ∃ t, Priced V (prices h x (rightBound (capacity C3)) (rightBound (u V))
      (rightBound (64+u V/2)) (rightBound (z V)) a b) (capFactor i) t := by
  have hu : 0 < u V := lt_of_lt_of_le (by norm_num) (Target.ordinary_bounds V).1
  have hm : 0 < 64 + u V/2 := by positivity
  unfold capFactor
  split
  · refine ⟨u V / (64+u V/2), ⟨div_pos hu hm,?_⟩,?_⟩
    · simp only [value_add,value_scale,value_unit,prices,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      rw [rightBound,rightBound,rightBound,Real.log_div hu.ne' hm.ne',sub_div,sub_eq_add_neg]
    · have hs := (Binary.bounds V).pos (div_pos hu hm).le
      simp only [value_add,value_scale,value_unit,prices,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      rw [z,Target.ordered_value V _ _ hm,Binary.homogeneity V hu.le hm,Binary.section_one,
        rightBound,rightBound,rightBound,Real.log_mul hm.ne' hs.ne',add_div]
      linarith
  split
  · have ht := Target.two V
    rw [Target.ordered_value V _ _ zero_lt_one,Binary.section_one] at ht
    refine ⟨2,⟨by norm_num,?_⟩,?_⟩
    · change value _ (unit 0) ≤ _
      rw [value_unit,prices,rightBound,div_self (Real.log_pos (by norm_num)).ne']
    · change _ ≤ value _ (unit 1)
      rw [value_unit,prices]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log ((Binary.bounds V).pos (by norm_num)) ht) (Real.log_pos (by norm_num)).le
  exact localFactor_ok (good_prices M _ _ _ _ _ _) i

theorem cost_le {v : ℕ → ℝ} {f : ℕ → Factor} (F : ∀ j, Priced V φ (f j) (v j))
    (n : ℕ) : rightBound (∏ j ∈ Finset.range n, Binary.s V (v j)) ≤ value φ (cost f n) := by
  have hp (j : ℕ) : 0 < Binary.s V (v j) := (Binary.bounds V).pos (F j).1.1.le
  induction n with
  | zero => simp [cost,rightBound,value]
  | succ n ih =>
    have hprod := Finset.prod_pos (s := Finset.range n) (fun j _ => hp j)
    rw [cost,value_add,Finset.prod_range_succ,rightBound,
      Real.log_mul hprod.ne' (hp n).ne',add_div]
    exact add_le_add ih (F n).2

end Shannon.Ledger
