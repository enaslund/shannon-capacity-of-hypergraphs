module

public import CompleteGraph.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-!
# Rounding a logarithmic cube-root bound by integer arithmetic

A formula (r,A,B,c) has units 10⁻⁴, 10⁻¹², 10⁻¹² and 10⁻¹⁵, respectively.
The denominator used in the computation is a lower bound on
10¹⁵(log(n − r) − c). We skip a candidate if this lower bound is zero.
-/

namespace Shannon.Complete.Trial.Table.Explicit
open Real Flower.Stream

structure Formula where
  r : ℕ
  A : ℕ
  B : ℕ
  c : ℕ

namespace Formula
variable (f : Formula)

def m (n : ℕ) := n*10^4-f.r

def divisor (n : ℕ) :=
  let e := ratio (f.m n) (10^4)
  e.gain - (e.loss + f.c)

def numerator (n : ℕ) := f.m n * (f.A * f.divisor n + f.B * 10^15) * 10^29

def digits (n : ℕ) := Nat.nthRoot 3 (f.numerator n / f.divisor n) + 1

def improve (n t : ℕ) := if 0 < f.divisor n then min t (f.digits n) else t

def Valid (n : ℕ) : Prop :=
  f.r < n * 10^4 ∧
  k n ^ 3 < ((n:ℝ)-f.r/10^4) *
    (f.A/10^12 + (f.B/10^12)/(log ((n:ℝ)-f.r/10^4)-f.c/10^15))

variable {f} {n : ℕ}

lemma lower (h : f.Valid n) (hd : 0 < f.divisor n) :
    (f.divisor n:ℝ)/10^15 ≤ log ((n:ℝ)-f.r/10^4)-f.c/10^15 := by
  have z : 0 < f.m n := Nat.sub_pos_of_lt h.1
  have s : f.divisor n + f.c + (ratio (f.m n) (10^4)).loss ≤
      (ratio (f.m n) (10^4)).gain := by
    simp only [divisor] at hd ⊢
    omega
  have e := LogBounds.lower (f.m n) (10^4) (f.divisor n + f.c) ⟨z,by decide,s⟩
  have eq : (f.m n:ℝ)/((10^4:ℕ):ℝ) = (n:ℝ)-f.r/10^4 := by
    rw [m,Nat.cast_sub h.1.le,Nat.cast_mul]
    push_cast
    ring
  rw [eq,Nat.cast_add,add_div] at e
  exact le_sub_iff_add_le.mpr e

lemma strict (h : f.Valid n) (hd : 0 < f.divisor n) :
    k n < (f.digits n:ℝ)/10^15 := by
  have h₀ := lower h hd
  have hm : 0 < f.m n := Nat.sub_pos_of_lt h.1
  have hm' : (n:ℝ)-f.r/10^4 = (f.m n:ℝ)/10^4 := by
    rw [m,Nat.cast_sub h.1.le,Nat.cast_mul]
    push_cast
    ring
  have hp : (0:ℝ) < f.divisor n := by exact_mod_cast hd
  have hj : f.numerator n < f.digits n ^ 3 * f.divisor n :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _)
  have e : (f.m n:ℝ) * (f.A * (f.divisor n:ℝ) + (f.B:ℝ)*10^15)*10^29 <
      (f.digits n:ℝ)^3*f.divisor n := by
    unfold numerator at hj
    exact_mod_cast hj
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  refine h.2.trans_le ?_
  have cmp := div_le_div_of_nonneg_left
    (show 0 ≤ (f.B:ℝ)/10^12 by positivity) (by positivity) h₀
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl cmp) (by rw [hm']; positivity)).trans ?_
  rw [hm']
  field_simp
  linarith only [e]

lemma improve_lt {t : ℕ} (h : f.Valid n) (e : k n < (t:ℝ)/10^15) :
    k n < (f.improve n t:ℝ)/10^15 := by
  unfold improve
  split
  next hd =>
    rcases min_choice t (f.digits n) with eq|eq
    · rw [eq]; exact e
    · rw [eq]; exact strict h hd
  exact e

end Formula
end Shannon.Complete.Trial.Table.Explicit
