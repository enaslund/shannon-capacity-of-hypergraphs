module

public import CompleteGraph.Growth

@[expose] public section

/-!
# Iterating weighted profiles with directed rounding

A profile and a depth j give a lower bound for the next logarithmic
capacity from any lower bound for the preceding one. A certificate for
a range of alphabets consists of those choices, integer lower logarithms
and the decimal floors to be printed.
-/

noncomputable section
namespace Shannon.Complete
open Real Growth

theorem Profile.advance {p h : ℝ} (line : Profile p h) (j n : ℕ) [NeZero n] :
    6^j * log (k (n+1)) ≥ 6^j * log (k n) + h +
      (1-p) * (3^j * (log 10 / 2 - log (k n)) - log 10 / 2) := by
  have g := (line.gain_bound _).trans (iterate j (log 10 / 2 - log (k n)))
  rw [gain_log (k_pos n)] at g
  have t := log_le_log (one_pos.trans_le (one_le_F _)) (F_step n)
  linarith only [g,mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 6^j)]

namespace Ladder
open Flower.Stream

structure Line where
  p : ℕ
  q : ℕ
  h : ℕ

def Line.Valid (l : Line) :=
  0 < l.p+l.q ∧ Profile ((l.p:ℝ)/(l.p+l.q:ℝ)) ((l.h:ℝ)/(l.p+l.q:ℝ))

def Line.next (l : Line) (j x y : ℕ) : Bool :=
  let c := 6^j * (l.p+l.q)
  let d := 3^j * l.q
  let a := 2302585092600000
  decide (2*c*y + 2*d*x + l.q*a ≤ 2*c*x + 2*l.h*10^15 + d*a)

def At (n x : ℕ) : Prop := (x:ℝ)/10^15 ≤ log (k n)

/-- A single step at scale s. The allowance a is any lower bound on s log 10. -/
lemma shift {s a : ℝ} (hs : 0 < s) (ha : a ≤ s * log 10)
    {p q h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < p+q)
    (line : Profile (p/(p+q)) (h/(p+q))) (j n : ℕ) [NeZero n] {x y : ℝ}
    (hx : x/s ≤ log (k n))
    (test : 2*(6^j*(p+q))*y + 2*(3^j*q)*x + q*a ≤
      2*(6^j*(p+q))*x + 2*h*s + 3^j*q*a) :
    y/s ≤ log (k (n+1)) := by
  have u := line.advance j n
  have v : 1 - p/(p+q) = q/(p+q) := by field_simp; ring
  rw [v] at u
  field_simp at u
  have nonneg : 0 ≤ 6^j*(p+q) - 3^j*q := sub_nonneg.mpr
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (le_add_of_nonneg_left hp)
      hq (by positivity))
  have aux : 0 ≤ (3:ℝ)^j*q - q := sub_nonneg.mpr
    (le_mul_of_one_le_left hq (one_le_pow₀ (by norm_num)))
  rw [div_le_iff₀ hs] at hx ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6^j*(p+q))
  linarith only [mul_le_mul_of_nonneg_left u hs.le, test,
    mul_le_mul_of_nonneg_left hx nonneg, mul_le_mul_of_nonneg_left ha aux]

theorem Line.Valid.step {l : Line} (h : l.Valid) {n : ℕ} [NeZero n] {j x y : ℕ}
    (hx : At n x) (t : l.next j x y = true) : At (n+1) y := by
  apply shift (a := 2302585092600000) (s := 10^15) (by norm_num)
    (by linarith only [LogBounds.ten.1]) (Nat.cast_nonneg l.p) (Nat.cast_nonneg l.q)
    (by exact_mod_cast h.1) h.2 j n hx
  exact_mod_cast of_decide_eq_true t

end Ladder
end Shannon.Complete
