module

public import Shannon.AdmArithmetic

@[expose] public section

/-!
# A lower approximation to the exponential discount

Start with 1 − s/2⁴⁸, round down to a dyadic fraction, then square 48
times with downward rounding. The price only needs the final numerator.
-/
namespace Shannon.Adm.Partition

def grid : ℕ := 10^10
def precision : ℕ := 2^112
def steps : ℕ := 2^48

def squares (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let t := squares a n; t*t/precision

def discount (tick : ℕ) :=
  frac (squares ((grid*steps - tick)*precision/(grid*steps)) 48) precision

private lemma pp : 0 < precision := by norm_num [precision]

private lemma down {a b : ℕ} (hb : 0 < b) :
    ((↑(a*precision/b):ℝ) / precision) ≤ (a:ℝ)/b := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr pp) (by positivity)]
  exact_mod_cast Nat.div_mul_le_self _ _

private lemma upper (a n : ℕ) :
    (squares a n:ℝ) / precision ≤ ((a:ℝ)/precision)^(2^n) := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [pow_succ,pow_mul,sq]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) ih)
    rw [squares,div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    simp only [Nat.cast_mul]
    have h : (0:ℝ) < precision := Nat.cast_pos.mpr pp
    field_simp
    rw [sq]
    exact_mod_cast Nat.div_mul_le_self (squares a n * squares a n) precision

lemma gp : 0 < grid := by norm_num [grid]

lemma discount_ok {y : ℕ → ℝ} (tick : ℕ) :
    OK y (discount tick) (Real.exp (-((tick:ℝ)/grid))) := by
  have hs : 0 < steps := by norm_num [steps]
  have hN : (0:ℝ) < steps := by positivity
  have hG : (0:ℝ) < grid := Nat.cast_pos.mpr gp
  unfold discount
  refine (frac_ok pp).weaken ((upper _ 48).trans ?_)
  have e : Real.exp (-((tick:ℝ)/grid)) =
      (Real.exp (-((tick:ℝ)/grid)/steps)) ^ steps := by
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hN.ne']
  rw [e]
  refine pow_le_pow_left₀ (by positivity) ((down (mul_pos gp hs)).trans ?_) steps
  by_cases h : tick ≤ grid * steps
  · refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Nat.cast_sub h,Nat.cast_mul]
    exact le_of_eq (by field_simp; ring)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
  exact (Real.exp_pos _).le

end Shannon.Adm.Partition
