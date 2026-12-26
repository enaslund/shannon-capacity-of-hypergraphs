module

public import Shannon.Integral

@[expose] public section

/-!
# A sufficient condition for a strict capacity lower bound

A row is the affine inequality obtained after taking logarithms of a
product or elementary comparison. This file combines the rows, accounts
for rounding the two profile coefficients at each frequency, evaluates
the integral over cells, and checks the final direction of the inequality.
It is independent of the search for the rows and their multipliers.
-/

noncomputable section

open Set MeasureTheory

namespace Shannon

private lemma rightBound_lower {p : ℝ} (hp : 1 / 10^12 ≤ p) : -40 ≤ rightBound p := by
  have hl : (1 : ℝ) / 2^40 ≤ p := le_trans (by norm_num) hp
  have hh := Real.log_le_log (by positivity) hl
  rw [one_div, Real.log_inv, Real.log_pow] at hh
  rw [rightBound, le_div_iff₀ (Real.log_pos (by norm_num))]
  norm_num at hh
  linarith

/-- Uniform bounds on the input frequencies admitted by the checker. -/
def InGrid (p : ℝ) : Prop := 1 / 10^12 ≤ p ∧ 1 / 10^12 ≤ 1-p

lemma InGrid.interior {p : ℝ} (hp : InGrid p) : p ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hp.1, sub_pos.mp (lt_of_lt_of_le (by norm_num) hp.2)⟩

lemma ProfileInequalities.grid_bounds {h x : ℝ → ℝ} (H : ProfileInequalities h x)
    {p : ℝ} (hp : InGrid p) : |h p| ≤ 1 ∧ |x p| ≤ 40 := by
  obtain ⟨hl,hu⟩ := H.price p hp.interior
  obtain ⟨hl',hu'⟩ := H.complement p hp.interior
  have hd : rightBound (1-p) = -leftBound p := by
    rw [rightBound, leftBound, neg_div, neg_neg]
  have hn : 0 ≤ h p := by
    linarith [mul_nonneg (sub_pos.mpr hp.interior.2).le hl,
      mul_nonpos_of_nonneg_of_nonpos hp.interior.1.le hu']
  have hh : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hr : rightBound (1/2) = -1 := by
    have ht : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [rightBound, one_div, Real.log_inv, neg_div, div_self ht]
  have he : leftBound (1/2) = 1 := by
    have heq : leftBound (1/2) = -rightBound (1/2) := by
      rw [leftBound, rightBound, show (1:ℝ) - 1/2 = 1/2 by norm_num, neg_div]
    rw [heq, hr, neg_neg]
  have h₀ := (H.price (1/2) hh).2
  have h₁ := (H.complement (1/2) hh).1
  rw [he] at h₀
  rw [hr] at h₁
  constructor
  · rw [abs_of_nonneg hn]
    linarith [(H.comparison (1/2) hh p hp.interior).2,
      mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr hp.interior.2).le,
      mul_le_mul_of_nonneg_left h₁ hp.interior.1.le]
  · rw [abs_le]
    constructor <;> linarith [rightBound_lower hp.1, rightBound_lower hp.2]

namespace Dual

/-- Half a unit in the last place of a rounded profile coefficient. -/
def tolerance : ℝ := 1 / (2 * 10^60)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rounding allowance is linear in the number of frequencies. -/
lemma rounded_le {x h : ℝ → ℝ} (P : ProfileInequalities h x)
    {p a b A B : ι → ℝ} (hp : ∀ i, InGrid (p i))
    (ha : ∀ i, |A i - a i| ≤ tolerance)
    (hb : ∀ i, |B i - b i| ≤ tolerance) :
    (∫ v, min 0 (residual p A B v) * density v) -
      Fintype.card ι * (41 * tolerance) ≤
      ∑ i, (a i * h (p i) + b i * x (p i)) := by
  apply sub_le_iff_le_add.mpr
  refine (P.integral_lower (p := p) (fun i ↦ (hp i).interior) A B).trans ?_
  have ht : 0 ≤ tolerance := by unfold tolerance; positivity
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₁,h₂⟩ := P.grid_bounds (hp i)
  have e₁ := mul_le_mul (ha i) h₁ (abs_nonneg _) ht
  have e₂ := mul_le_mul (hb i) h₂ (abs_nonneg _) ht
  rw [← abs_mul] at e₁ e₂
  linarith [(le_abs_self _).trans e₁, (le_abs_self _).trans e₂]

/-- The target contributes minus `d*T`. The coefficients on the three
auxiliary prices are zero in the sunflower specialization. -/
structure Row (ι : Type*) where
  c : ℝ
  a : ι → ℝ
  b : ι → ℝ
  u : ℝ
  m : ℝ
  z : ℝ
  d : ℝ

def Row.eval (r : Row ι) (p : ι → ℝ) (h x : ℝ → ℝ) (U M Z T : ℝ) : ℝ :=
  r.c + (∑ i, (r.a i * h (p i) + r.b i * x (p i))) +
    r.u * U + r.m * M + r.z * Z - r.d * T

/-- Sum the rows with their actual weights. No normalization is needed. -/
def combine (rows : κ → Row ι) (w : κ → ℝ) : Row ι where
  c := ∑ j, w j * (rows j).c
  a i := ∑ j, w j * (rows j).a i
  b i := ∑ j, w j * (rows j).b i
  u := ∑ j, w j * (rows j).u
  m := ∑ j, w j * (rows j).m
  z := ∑ j, w j * (rows j).z
  d := ∑ j, w j * (rows j).d

theorem combine_eval (rows : κ → Row ι) (w : κ → ℝ)
    (p : ι → ℝ) (h x : ℝ → ℝ) (U M Z T : ℝ) :
    (combine rows w).eval p h x U M Z T =
      ∑ j, w j * (rows j).eval p h x U M Z T := by
  simp only [Row.eval, combine, Finset.sum_mul, mul_sub, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  rw [Finset.sum_comm (f := fun (i : ι) (j : κ) ↦ w j * ((rows j).a i * h (p i))),
    Finset.sum_comm (f := fun (i : ι) (j : κ) ↦ w j * ((rows j).b i * x (p i)))]

/-- The capset argument can improve the constant and the ordinary and
arm coefficients without changing either profile vector. -/
def Row.adjust (r : Row ι) (dc du dz : ℝ) : Row ι :=
  { r with c := r.c + dc, u := r.u + du, z := r.z + dz }

/-- A signed allowance `e j` accounts for any slack or price shift in row j.
An adjustment is valid if the combined allowances pay for it. -/
theorem combine_adjusted {rows : κ → Row ι} {w e : κ → ℝ}
    {p : ι → ℝ} {h x : ℝ → ℝ} {U M Z T dc du dz : ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (valid : ∀ j, (rows j).eval p h x U M Z T ≤ e j)
    (balance : (∑ j, w j * e j) + dc + du * U + dz * Z ≤ 0) :
    ((combine rows w).adjust dc du dz).eval p h x U M Z T ≤ 0 := by
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    mul_le_mul_of_nonneg_left (valid j) (hw j))
  rw [← combine_eval] at hv
  simp only [Row.eval, Row.adjust] at hv ⊢
  linarith

theorem combine_nonpositive {rows : κ → Row ι} {w : κ → ℝ}
    {p : ι → ℝ} {h x : ℝ → ℝ} {U M Z T : ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (valid : ∀ j, (rows j).eval p h x U M Z T ≤ 0) :
    (combine rows w).eval p h x U M Z T ≤ 0 := by
  rw [combine_eval]
  exact Finset.sum_nonpos (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw j) (valid j))

/-- The three adverse endpoint substitutions of the standalone proof. -/
def Row.endpoint (r : Row ι) : ℝ :=
  31/4 * min 0 r.u + 8 * min 0 r.m + 9 * min 0 r.z

private lemma choose_endpoint {v w : ℝ} (h : v ∈ Icc 0 w) (a : ℝ) :
    w * min 0 a ≤ a * v := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonpos_left h.2 (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h.1)

/-- Lower bound on the logarithm of the target. Every ingredient except
the inequalities `P` and `valid` and the box bounds is finite arithmetic. -/
theorem rate_lower {r : Row ι} {h x : ℝ → ℝ} (P : ProfileInequalities h x)
    {p A B : ι → ℝ} (hp : ∀ i, InGrid (p i))
    {U M Z T : ℝ} (hu : U ∈ Icc 0 (31/4)) (hm : M ∈ Icc 0 8) (hz : Z ∈ Icc 0 9)
    (valid : r.eval p h x U M Z T ≤ 0)
    (hd : 0 < r.d) (ha : ∀ i, |A i - r.a i| ≤ tolerance)
    (hb : ∀ i, |B i - r.b i| ≤ tolerance)
    {cut L H : ℕ → ℝ} {n : ℕ} (start : cut 0 = 0) (stop : cut n = 1)
    (cells : ∀ k < n, Cell p A B (cut k) (cut (k+1)) (L k) (H k)) :
    (r.c + (∑ k ∈ Finset.range n, contribution (cut k) (cut (k+1)) (L k) (H k))
      - Fintype.card ι * (41 * tolerance) + r.endpoint) / r.d ≤ T := by
  rw [div_le_iff₀ hd, sum_contributions (fun i ↦ (hp i).interior) start stop cells,
    Row.endpoint]
  rw [Row.eval] at valid
  linarith [rounded_le P hp ha hb, choose_endpoint hu r.u, choose_endpoint hm r.m,
    choose_endpoint hz r.z]

/-- The last test uses a *lower* bound on the log of the reciprocal.
In particular a zero margin would not suffice for a strict lower bound. -/
theorem strict_lower {F target rate reciprocal : ℝ} (hf : 0 < F) (ht : 0 < target)
    (lower : rate ≤ rightBound target) (inverse : reciprocal ≤ rightBound (1/F))
    (strict : -reciprocal < rate) : F < target := by
  have hlt : -rightBound (1/F) < rightBound target :=
    (neg_le_neg inverse).trans_lt (strict.trans_le lower)
  rw [rightBound, rightBound, one_div, Real.log_inv, neg_div, neg_neg,
    div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num))] at hlt
  exact (Real.log_lt_log_iff hf ht).mp hlt

end Dual

end Shannon
