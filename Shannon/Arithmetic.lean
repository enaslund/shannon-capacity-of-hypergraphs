module

public import Shannon.Ledger
public import Shannon.Logarithm

@[expose] public section

/-!
# Rational arithmetic on sparse expressions

The merge adds coefficients with the same key when its inputs are sorted.
All value identities remain true for unsorted inputs. The logarithms in
mixtures are always taken with nonnegative shares.
-/

namespace Shannon.Ledger

def scale (q : ℚ) (e : Expr) : Expr :=
  if q = 0 then [] else if q = 1 then e else e.map fun t => (t.1,q * t.2)

def add (e f : Expr) : Expr :=
  match e, f with
  | [], f => f
  | e, [] => e
  | (i,a)::e, (j,b)::f =>
    if i < j then (i,a) :: add e ((j,b)::f)
    else if i = j then
      let c := a+b
      if c = 0 then add e f else (i,c) :: add e f
    else (j,b) :: add ((i,a)::e) f
termination_by e.length + f.length
decreasing_by all_goals simp <;> omega

def unit (i : ℕ) : Expr := [(i,1)]

def constQ (v : ℚ) : Expr := if v = 0 then [] else [(0,v)]

@[simp] theorem value_scale (φ : ℕ → ℝ) (q : ℚ) (e : Expr) :
    value φ (scale q e) = (q:ℝ) * value φ e := by
  unfold scale
  split
  next h => simp [h,value]
  split
  next h => simp [h]
  induction e with
  | nil => simp [value]
  | cons a e ih =>
    simp only [value,List.map_cons,List.sum_cons,Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem cons (φ : ℕ → ℝ) (i : ℕ) (q : ℚ) (e : Expr) :
    value φ ((i,q)::e) = (q:ℝ) * φ i + value φ e := by simp [value]

@[simp] theorem value_add (φ : ℕ → ℝ) (e f : Expr) :
    value φ (add e f) = value φ e + value φ f := by
  fun_induction add e f
  · simp [value]
  · simp [value]
  · simp only [cons, *]
    ring
  · rename_i a e j b f c hc _ ih
    have hz := congrArg (fun r : ℚ => (r:ℝ)) hc
    simp only [c,Rat.cast_add,Rat.cast_zero] at hz
    simp only [cons, ih]
    linarith only [congrArg (fun u : ℝ => u * φ j) hz]
  · rename_i a e j b f c _ _ ih
    simp only [cons,c,Rat.cast_add, ih]
    ring
  · simp only [cons, *]
    ring

@[simp] theorem value_unit (φ : ℕ → ℝ) (i : ℕ) :
    value φ (unit i) = φ i := by simp [value,unit]

@[simp] theorem value_constQ {φ : ℕ → ℝ} (h : φ 0 = 1) (v : ℚ) :
    value φ (constQ v) = (v:ℝ) := by
  unfold constQ
  split <;> simp [value, *]


/-! A shorter logarithm for the many entropy constants in product rows.
Only the lower direction is needed, so every positive series term may
be rounded down. Powers and partial sums are stored in units 2^(-88). -/

def s : ℕ := 2^88

def step (u v : ℕ) : ℕ := (u * v) >>> 88

def series (u w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u,0)
  | k+1 =>
    let z := series u w k
    if z.1 = 0 then z else
      (step z.1 w,z.2 + 2*z.1 / (2*k+1))

def radix : ℕ := 10^22
def denom : ℕ := Logarithm.lnUpper 2 1 * s

def mantissa (n d : ℕ) : ℕ :=
  let u := (n-d)*s / (n+d)
  let z := (series u (step u u) 28).2
  z * Logarithm.scale * radix / denom

def exponent (n d : ℕ) : ℕ :=
  if n * 2^d.log2 < d * 2^n.log2 then d.log2+1 else d.log2

/-- Lower bound in bits, with the fractional part rounded down to 22 places. -/
def lg (n d : ℕ) : ℚ :=
  let i := n.log2
  let j := exponent n d
  let m := mantissa (n * 2^j) (d * 2^i)
  ((i:ℚ) - j) + m / (radix:ℚ)

private lemma step_le {u v : ℕ} {a b : ℝ} (hu : (u:ℝ) ≤ s*a)
    (hv : (v:ℝ) ≤ s*b) : (step u v:ℝ) ≤ s*(a*b) := by
  have hs : (0:ℝ) < s := by unfold s; positivity
  rw [step,Nat.shiftRight_eq_div_pow]
  refine Nat.cast_div_le.trans ((div_le_iff₀ hs).mpr ?_)
  rw [Nat.cast_mul]
  exact (mul_le_mul hu hv (by positivity) ((Nat.cast_nonneg _).trans hu)).trans_eq (by ring)

private lemma series_le {u : ℕ} {t : ℝ} (ht : 0 ≤ t) (hu : (u:ℝ) ≤ s*t)
    (k : ℕ) :
    ((series u (step u u) k).1:ℝ) ≤ s*t^(2*k+1) ∧
    ((series u (step u u) k).2:ℝ) ≤
      2*s*(∑ i ∈ Finset.range k, t^(2*i+1) / (2*i+1)) := by
  induction k with
  | zero => simpa [series] using hu
  | succ k ih =>
    have h := step_le ih.1 (step_le hu hu)
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, sq t]
    rw [Finset.sum_range_succ,mul_add,series]
    split
    next hz =>
      rw [hz,Nat.cast_zero]
      exact ⟨by positivity, ih.2.trans (le_add_of_nonneg_right (by positivity))⟩
    next =>
      refine ⟨h,?_⟩
      rw [Nat.cast_add]
      apply add_le_add ih.2
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [← mul_div_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [ih.1]) (by positivity)


private lemma lower_ln {n d : ℕ} (hd : 0 < d) (h : d ≤ n) :
    let u := (n-d)*s / (n+d)
    ((series u (step u u) 28).2:ℝ) ≤ s * Real.log ((n:ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (d:ℝ) ≤ n := by exact_mod_cast h
  let t := ((n:ℝ)-d)/(n+d)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (by positivity)
  have ht' : t < 1 := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+d)).mpr (by linarith)
  have he : (1+t)/(1-t) = (n:ℝ)/d := by
    rw [div_eq_div_iff (by linarith) hd'.ne']
    unfold t
    field_simp
    ring
  have hu : (↑((n-d)*s / (n+d)) : ℝ) ≤ s*t := by
    refine Nat.cast_div_le.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, mul_comm _ (s:ℝ), mul_div_assoc]
  have hm := Real.sum_range_le_log_div ht ht' 28
  rw [he] at hm
  exact (series_le ht hu 28).2.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : (0:ℝ) ≤ 2*s)).trans_eq (by ring))

private lemma ratio_le {a b c d u v r : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hd : 0 < d) (hv : 0 < v) (hr : 0 < r)
    (hm : a ≤ c * u) (hh : d*v ≤ b) : a*d*r / (b*c) ≤ u/v*r := by
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hd.le) hr.le
  have hd' := mul_le_mul_of_nonneg_right hh hc.le
  refine (div_le_div₀ (le_trans (by positivity) hn) hn (by positivity) hd').trans_eq ?_
  field_simp

private lemma mantissa_le {n d : ℕ} (hd : 0 < d) (h : d ≤ n) :
    (mantissa n d:ℝ) / radix ≤ rightBound ((n:ℝ)/d) := by
  have hh := (Logarithm.ln_bounds (n := 2) (d := 1) one_pos (by norm_num) (by norm_num)).2
  rw [Nat.cast_ofNat,Nat.cast_one,div_one] at hh
  have h₁ : (0:ℝ) < s := by unfold s; positivity
  have h₂ : (0:ℝ) < Logarithm.scale := by unfold Logarithm.scale; positivity
  have h₃ : (0:ℝ) < radix := by unfold radix; positivity
  have h₄ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mantissa,rightBound,div_le_iff₀ h₃]
  refine Nat.cast_div_le.trans ?_
  unfold denom
  push_cast
  exact ratio_le (Nat.cast_nonneg _) h₁ h₂ h₄ h₃ (lower_ln hd h) hh

theorem lg_le (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (lg n d : ℝ) ≤ rightBound ((n:ℝ)/d) := by
  have h : d * 2^n.log2 ≤ n * 2^(exponent n d) := by
    unfold exponent
    split
    · have hu : d < 2 * 2^d.log2 := by
        rw [Nat.log2_eq_log_two, mul_comm, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      exact (Nat.mul_le_mul hu.le (Nat.log2_self_le hn.ne')).trans_eq
        (by rw [pow_succ]; ring)
    next h => exact le_of_not_gt h
  unfold lg
  push_cast
  refine (add_le_add le_rfl (mantissa_le (by positivity) h)).trans_eq ?_
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold rightBound
  push_cast
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hn'.ne' (by positivity), Real.log_mul hd'.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div hn'.ne' hd'.ne']
  field_simp
  ring


def entropyTerm (i : ℕ) : ℚ :=
  if i = 0 then 0 else (i / (10^12 : ℚ)) * lg (10^12) i

/-- The scalar contribution can be cached by the share index alone. -/
def mixCost (i : ℕ) : ℚ := entropyTerm i + entropyTerm (10^12-i)

def mixWith (i : ℕ) (q : ℚ) (e f : Expr) : Expr :=
  add (constQ q) (add (scale (i / (10^12:ℚ)) e)
    (scale (((10^12-i:ℕ):ℚ) / 10^12) f))

def mixture (i : ℕ) (e f : Expr) : Expr := mixWith i (mixCost i) e f

private lemma entropy_le (i : ℕ) :
    (entropyTerm i:ℝ) ≤ (i / (10^12 : ℝ)) * rightBound (1 / (i / (10^12:ℝ))) := by
  by_cases hi : i = 0
  · simp [hi,entropyTerm]
  rw [entropyTerm, ite_eq_right hi, one_div, inv_div]
  have hh := lg_le (10^12) i (by norm_num) (Nat.pos_of_ne_zero hi)
  norm_num at hh ⊢
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem mixWith_le {φ : ℕ → ℝ} (h : φ 0 = 1) {i : ℕ} (hi : i ≤ 10^12)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {e f : Expr}
    (he : value φ e ≤ rightBound a) (hf : value φ f ≤ rightBound b)
    {q : ℚ} (hq : q = mixCost i) : value φ (mixWith i q e f) ≤ rightBound (a+b) := by
  let j := 10^12-i
  have hsum : i / (10^12:ℝ) + j / (10^12:ℝ) = 1 := by
    rw [← add_div,← Nat.cast_add]
    unfold j
    rw [Nat.add_sub_of_le hi]
    norm_num
  have hh := weighted_log_sum (ι := Fin 2) (a := ![a,b])
      (w := ![i/(10^12:ℝ),j/(10^12:ℝ)]) (lower := ![value φ e,value φ f])
      (by intro k; fin_cases k <;> simp [ha,hb])
      (by intro k; fin_cases k <;> simp [div_nonneg])
      (by simpa [Fin.sum_univ_two] using hsum)
      (by intro k; fin_cases k <;> simp [he,hf])
  simp [Fin.sum_univ_two] at hh
  rw [mixWith,value_add,value_add,value_constQ h,value_scale,value_scale,hq,mixCost]
  push_cast
  change (entropyTerm i:ℝ) + (entropyTerm j:ℝ) +
    (i / (10^12:ℝ) * value φ e + j / (10^12:ℝ) * value φ f) ≤ _
  have e₁ := entropy_le i
  have e₂ := entropy_le j
  simp only [one_div, inv_div] at e₁ e₂
  linarith only [hh,e₁,e₂]

theorem mixture_le {φ : ℕ → ℝ} (h : φ 0 = 1) {i : ℕ} (hi : i ≤ 10^12)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {e f : Expr}
    (he : value φ e ≤ rightBound a) (hf : value φ f ≤ rightBound b) :
    value φ (mixture i e f) ≤ rightBound (a+b) :=
  mixWith_le h hi ha hb he hf rfl

end Shannon.Ledger
