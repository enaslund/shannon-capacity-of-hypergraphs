module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
## A Fourier estimate on odd cyclic groups

The Fourier coefficients are normalized averages, so their squared norms
sum to the mean square. The midpoint frequency in the progression count
is -2 times the endpoint frequency.
-/

noncomputable section
namespace TorusNote
open Finset ZMod
open scoped ComplexConjugate BigOperators

variable {m : ℕ} [NeZero m]

def coeff (f : ZMod m → ℝ) (r : ZMod m) : ℂ := 𝔼 x, (f x : ℂ) * stdAddChar (x*r)

private lemma orthogonal (t : ZMod m) :
    ∑ r : ZMod m, stdAddChar (t*r) = if t = 0 then (m:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar m h)

lemma inversion (f : ZMod m → ℝ) (x : ZMod m) :
    ∑ r, coeff f r * stdAddChar (-(x*r)) = (f x : ℂ) := by
  simp only [coeff, expect_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← sub_mul]
  rw [← expect_sum_comm]
  simp only [← mul_sum, orthogonal, sub_eq_zero]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have hm := NeZero.pos m
  simp [mul_ite, sum_ite_eq', hm.ne']

lemma parseval (f : ZMod m → ℝ) :
    ∑ r, ‖coeff f r‖^2 = 𝔼 x, (f x)^2 := by
  have hc (r) : conj (coeff f r) =
      𝔼 x, (f x : ℂ) * stdAddChar (-(x*r)) := by
    simp only [coeff, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast,
      map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simp only [Complex.sq_norm, ← Complex.mul_conj, hc, mul_expect]
  simp_rw [mul_left_comm (coeff f _) ((f _ : ℝ) : ℂ)]
  rw [← expect_sum_comm]
  simp only [← mul_sum, inversion, Complex.ofReal_mul, sq]

def triples (a b c : ZMod m → ℝ) : ℝ := 𝔼 x, 𝔼 y, a x * b y * c (2*y-x)

lemma triples_fourier (a b c : ZMod m → ℝ) :
    (triples a b c : ℂ) = ∑ r, coeff a r * coeff b (-2*r) * coeff c r := by
  simp only [triples, Complex.ofReal_expect, Complex.ofReal_mul]
  conv_lhs =>
    enter [2, x, 2, y, 2]
    rw [← inversion c]
  simp only [mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro r _
  have h (f : ZMod m → ℝ) r : coeff f r = 𝔼 x, (f x : ℂ) * stdAddChar (x*r) := rfl
  rw [h a, h b, Fintype.expect_mul_expect, expect_mul]
  apply expect_congr rfl
  intro x _
  rw [expect_mul]
  apply expect_congr rfl
  intro y _
  rw [show -((2*y-x)*r) = x*r + y*(-2*r) by ring, AddChar.map_add_eq_mul]
  ring

def Low (f : ZMod m → ℝ) (e : ℝ) := ∀ r, ‖coeff f r‖ ≤ e

private lemma product_bound {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (h : a ≤ e ∨ b ≤ e ∨ c ≤ e) :
    a*b*c ≤ e*(a^2+b^2+c^2) := by
  rcases h with h | h | h
  · have h' : b*c ≤ a^2+b^2+c^2 := by nlinarith [sq_nonneg (b-c), sq_nonneg a]
    rw [mul_assoc]
    exact mul_le_mul h h' (by positivity) he
  · have h' : a*c ≤ a^2+b^2+c^2 := by nlinarith [sq_nonneg (a-c), sq_nonneg b]
    rw [mul_comm a b,mul_assoc]
    exact mul_le_mul h h' (by positivity) he
  · have h' : a*b ≤ a^2+b^2+c^2 := by nlinarith [sq_nonneg (a-b), sq_nonneg c]
    rw [mul_comm _ c]
    exact mul_le_mul h h' (by positivity) he

theorem triples_small {a b c : ZMod m → ℝ} {M e : ℝ} (hm : Odd m)
    (ha : ∀ x, |a x| ≤ M) (hb : ∀ x, |b x| ≤ M) (hc : ∀ x, |c x| ≤ M)
    (he : 0 ≤ e) (h : Low a e ∨ Low b e ∨ Low c e) :
    |triples a b c| ≤ 3*e*M^2 := by
  have bound (f : ZMod m → ℝ) (hf : ∀ x, |f x| ≤ M) :
      ∑ r, ‖coeff f r‖^2 ≤ M^2 := by
    rw [parseval]
    apply expect_le univ_nonempty
    intro x _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  have h2 : IsUnit (-2 : ZMod m) := by
    have h' := (isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
    simpa using h'.neg
  have hb' : ∑ r, ‖coeff b (-2*r)‖^2 ≤ M^2 := by
    refine le_trans (le_of_eq ?_) (bound b hb)
    exact Fintype.sum_bijective (fun r : ZMod m => -2*r)
      (Finite.injective_iff_bijective.mp (fun _ _ h => h2.mul_right_inj.mp h)) _ _ fun _ => rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, triples_fourier]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ r, e * (‖coeff a r‖^2 + ‖coeff b (-2*r)‖^2 + ‖coeff c r‖^2))
  · refine sum_le_sum (fun r _ => ?_)
    rw [norm_mul,norm_mul]
    apply product_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) he
    exact h.imp (fun h => h r) (Or.imp (fun h => h _) (fun h => h r))
  · rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (bound a ha) hb')
      (bound c hc)) he).trans_eq (by ring)

lemma triples_sub (a b c a' b' c' : ZMod m → ℝ) :
    triples a b c - triples a' b' c' =
      triples (a-a') b c + triples a' (b-b') c + triples a' b' (c-c') := by
  simp only [triples, ← expect_sub_distrib, ← expect_add_distrib, Pi.sub_apply]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  ring

theorem triples_change {a b c a' b' c' : ZMod m → ℝ} {M e : ℝ} (hm : Odd m)
    (ha : ∀ x, a x ∈ Set.Icc 0 M) (hb : ∀ x, b x ∈ Set.Icc 0 M)
    (hc : ∀ x, c x ∈ Set.Icc 0 M) (ha' : ∀ x, a' x ∈ Set.Icc 0 M)
    (hb' : ∀ x, b' x ∈ Set.Icc 0 M) (hc' : ∀ x, c' x ∈ Set.Icc 0 M)
    (he : 0 ≤ e) (hla : Low (a-a') e) (hlb : Low (b-b') e) (hlc : Low (c-c') e) :
    |triples a b c - triples a' b' c'| ≤ 9*e*M^2 := by
  have ub {f : ZMod m → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 M) (x) : |f x| ≤ M := by
    rw [abs_of_nonneg (hf x).1]
    exact (hf x).2
  have db {f g : ZMod m → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 M)
      (hg : ∀ x, g x ∈ Set.Icc 0 M) (x) : |(f-g) x| ≤ M := by
    simp only [Pi.sub_apply,abs_le]
    constructor <;> linarith [(hf x).1,(hf x).2,(hg x).1,(hg x).2]
  rw [triples_sub]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (triples_small hm (db ha ha') (ub hb) (ub hc) he (.inl hla))
      (triples_small hm (ub ha') (db hb hb') (ub hc) he (.inr (.inl hlb)))))
    (triples_small hm (ub ha') (ub hb') (db hc hc') he (.inr (.inr hlc))))
  exact le_of_eq (by ring)

end TorusNote
