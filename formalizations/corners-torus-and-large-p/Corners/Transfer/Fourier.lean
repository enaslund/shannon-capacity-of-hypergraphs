module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Fourier control of a displacement in the third argument

Inversion and Parseval are adapted from TorusNote.Fourier (Apache-2.0).
-/

noncomputable section
namespace Corners.Transfer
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

def triples (a b c : ZMod m → ℝ) (t : ZMod m) : ℝ :=
  𝔼 x, 𝔼 y, a x * b y * c (x+y-t)

lemma expansion (a b c : ZMod m → ℝ) (t : ZMod m) :
    (triples a b c t : ℂ) =
      ∑ r, coeff a (-r) * coeff b (-r) * coeff c r * stdAddChar (t*r) := by
  simp only [triples, Complex.ofReal_expect, Complex.ofReal_mul]
  conv_lhs =>
    enter [2, x, 2, y, 2]
    rw [← inversion c]
  simp only [mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro r _
  have h (f : ZMod m → ℝ) r : coeff f r = 𝔼 x, (f x : ℂ) * stdAddChar (x*r) := rfl
  rw [h a, h b, Fintype.expect_mul_expect]
  simp only [expect_mul]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  rw [show -((x+y-t)*r) = x*(-r) + y*(-r) + t*r by ring, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

lemma energy {f : ZMod m → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ r, ‖coeff f r‖^2 ≤ 1 := by
  rw [parseval]
  exact expect_le univ_nonempty (fun x _ => by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2)

lemma reflected {f : ZMod m → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ r, ‖coeff f (-r)‖^2 ≤ 1 :=
  (Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)).trans_le (energy hf)

theorem stable {a b c : ZMod m → ℝ} {t : ZMod m} {ε : ℝ} (he : 0 < ε)
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hc : ∀ r, ‖coeff c r * (stdAddChar (t*r) - 1)‖ ≤ ε) :
    triples a b c 0 ≤ triples a b c t + 2*ε := by
  suffices |triples a b c t - triples a b c 0| ≤ 2*ε by linarith [(abs_le.mp this).1]
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,expansion,expansion,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ r, (‖coeff a (-r)‖^2 + ‖coeff b (-r)‖^2) * ε)
  · refine sum_le_sum fun r _ => ?_
    rw [zero_mul,AddChar.map_zero_eq_one,mul_one,← mul_sub_one, mul_assoc, norm_mul, norm_mul]
    refine mul_le_mul ?_ (hc r) (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖coeff a (-r)‖ - ‖coeff b (-r)‖), sq_nonneg (‖coeff a (-r)‖),
      sq_nonneg (‖coeff b (-r)‖)]
  · rw [← sum_mul,sum_add_distrib]
    gcongr
    linarith [reflected ha,reflected hb]

end Corners.Transfer
