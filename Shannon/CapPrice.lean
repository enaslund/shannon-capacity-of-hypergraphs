module

public import Shannon.CapTree
public import Shannon.CapShell

@[expose] public section

/-!
# Elementary comparisons for the active-layer certificate

Slots 2 and 3 hold the input and output for a positive affine sum or
a local signed schedule. In a binary comparison they hold the two
inputs and slot 4 holds the output.
-/
namespace Shannon.CapPrice
open Tensor (Global)
open Ledger Target

variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def residual (e : Expr) (k : ℕ) : Expr := add e (scale (-1) (unit k))

theorem residual_ok {e : Expr} {a : ℝ} {k : ℕ} (A : Est φ e a) (h : φ k = rightBound a) :
    value φ (residual e k) ≤ 0 := by
  simp only [residual,value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul,
    value_unit,h,← sub_eq_add_neg]
  exact sub_nonpos.mpr A.2

theorem slot {a : ℝ} {i : ℕ} (ha : 0 < a) (eq : φ i = rightBound a) :
    Est φ (unit i) a := ⟨ha,by rw [value_unit,eq]⟩

theorem rat (z : φ 0 = 1) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Est φ (constQ (lg n d)) ((n:ℝ)/d) := by
  refine ⟨by positivity,?_⟩
  rw [value_constQ z]
  exact lg_le n d hn hd

def mix (a b c d w : ℕ) : Expr :=
  residual (mixture (min w (10^12)) (constQ (lg a b))
    (add (constQ (lg c d)) (unit 2))) 3

theorem mix_ok (z : φ 0 = 1) {u v : ℝ} (hu : 0 < u)
    (i : φ 2 = rightBound u) (j : φ 3 = rightBound v) (a b c d w : ℕ)
    (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
    (e : (a:ℝ)/b + (c:ℝ)/d * u = v) : value φ (mix a b c d w) ≤ 0 :=
  residual_ok (Est.mix z w (rat z p.1 p.2.1) ((rat z p.2.2.1 p.2.2.2).mul (slot hu i)))
    (by rw [e,j])

def signedRow (a b : ℕ) (t : ProductInput) : Expr :=
  residual (localProduct t (add (constQ (lg a b)) (unit 2))) 3

theorem signed_ok (G : Good V h x φ) {u v : ℝ} (hu : 0 < u)
    (i : φ 2 = rightBound u) (j : φ 3 = rightBound v) (a b : ℕ) (t : ProductInput)
    (p : 0 < a ∧ 0 < b)
    (e : A V 12 ((a:ℝ)/b * u) ((a:ℝ)/b * u) = v) : value φ (signedRow a b t) ≤ 0 :=
  residual_ok (localRun_sound V t.atPos t.term t.prog _ _ _ G
    ((rat G.zero p.1 p.2).mul (slot hu i))) (by rw [e,j])

def binary (i : ℕ) : Expr := residual (gate i (unit 2) (unit 3)) 4

theorem binary_ok (G : Good V h x φ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (i : φ 2 = rightBound u) (j : φ 3 = rightBound v)
    (k : φ 4 = rightBound (S V u v)) (p : ℕ) : value φ (binary p) ≤ 0 :=
  residual_ok (Rank.gate_est G p (slot hu i) (slot hv j)) k

theorem two_ok (G : Good V h x φ) : Est φ (unit 0) 2 := by
  refine slot (by norm_num) ?_
  rw [G.zero,rightBound,div_self (Real.log_pos (by norm_num)).ne']

def target (i : ℕ) : Expr := residual (gate i (unit 0) []) 1

theorem target_ok (G : Good V h x φ) (i : φ 1 = rightBound (capacity C3)) (p : ℕ) :
    value φ (target p) ≤ 0 := by
  have t := Rank.gate_est G p (two_ok G) (Est.one _)
  have e : Est φ (gate p (unit 0) []) (capacity C3) :=
    ⟨t.1.trans_le (Target.two V), t.2.trans (div_le_div_of_nonneg_right
      (Real.log_le_log t.1 (Target.two V)) (Real.log_pos (by norm_num)).le)⟩
  exact residual_ok e i

def point (i : ℕ) : Expr := residual (residual (gate i [] (unit 2)) 0) 2

theorem point_ok (G : Good V h x φ) {q : ℝ} (hq : 0 < q) (hs : S V 1 q ≤ 2*q)
    (i : φ 2 = rightBound q) (p : ℕ) : value φ (point p) ≤ 0 := by
  have t := Rank.gate_est G p (Est.one _) (slot hq i)
  have le := t.2.trans (div_le_div_of_nonneg_right (Real.log_le_log t.1 hs)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  rw [Real.log_mul (by norm_num) hq.ne',add_div,div_self (Real.log_pos (by norm_num)).ne',
    ← rightBound] at le
  simp only [point,residual,value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul,
    value_unit,i,G.zero]
  linarith only [le]

theorem fixed_ok (z : φ 0 = 1) (i : φ 2 = rightBound 160) :
    value φ (residual (constQ (lg 160 1)) 2) ≤ 0 :=
  residual_ok (Est.num z 160 (by decide)) (by simpa only [Nat.cast_ofNat])

end Shannon.CapPrice
