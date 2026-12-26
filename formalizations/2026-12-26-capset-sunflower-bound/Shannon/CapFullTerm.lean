module

public import Shannon.CapFullDef
public import Shannon.CapPrice

@[expose] public section

/-!
# Positive arithmetic for the early rank selectors

An expression has five positive inputs. Its ordinary value is independent
of both the binary frequencies and the rational shares used to lower
bound its logarithm. These shares may have arbitrary denominators.
-/
namespace Shannon.CapFull
open Tensor (Global)
open Target Ledger

def qlog (q : ℚ) := constQ (lg q.num.natAbs q.den)

theorem qlog_ok {φ : ℕ → ℝ} (z : φ 0 = 1) {r : ℚ} (hr : 0 < r) :
    Est φ (qlog r) (r:ℝ) := by
  have hn := Rat.num_pos.mpr hr
  have e : ((r.num.natAbs:ℕ):ℝ) = r.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn.le]
  rw [Rat.cast_def,← e]
  exact CapPrice.rat z (Int.natAbs_pos.mpr hn.ne') r.den_pos

def join (w : ℚ) (e f : Expr) : Expr :=
  if 0 < w ∧ w < 1 then
    add (scale w (add e (qlog (1/w)))) (scale (1-w) (add f (qlog (1/(1-w)))))
  else e

theorem join_ok {φ : ℕ → ℝ} (z : φ 0 = 1) (w : ℚ)
    {e f : Expr} {a b : ℝ} (A : Est φ e a) (B : Est φ f b) :
    Est φ (join w e f) (a+b) := by
  refine ⟨add_pos A.1 B.1,?_⟩
  unfold join
  split
  next hw =>
    have h₁ := Rat.cast_pos (K := ℝ) |>.mpr hw.1
    have h₂ := Rat.cast_pos (K := ℝ) |>.mpr (sub_pos.mpr hw.2)
    have r := (qlog_ok z (one_div_pos.mpr hw.1)).2
    have s := (qlog_ok z (one_div_pos.mpr (sub_pos.mpr hw.2))).2
    push_cast at r s h₂
    have t := weighted_log_sum (ι := Fin 2) (a := ![a,b]) (w := ![(w:ℝ),1-w])
      (lower := ![value φ e,value φ f])
      (by intro i; fin_cases i <;> simp [A.1,B.1])
      (by intro i; fin_cases i <;> simp [h₁.le,h₂.le])
      (by simp [Fin.sum_univ_two])
      (by intro i; fin_cases i <;> simp [A.2,B.2])
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at t
    rw [value_add,value_scale,value_scale,value_add,value_add,Rat.cast_sub,Rat.cast_one]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl r) h₁.le)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl s) h₂.le)) t
  next =>
    exact A.2.trans (div_le_div_of_nonneg_right
      (Real.log_le_log A.1 (le_add_of_nonneg_right B.1.le))
      (Real.log_pos (by norm_num)).le)

inductive Term where
  | slot (i : Fin 5)
  | lit (r : ℚ)
  | prod (a b : Term)
  | sum (w : ℚ) (a b : Term)
  | ordered (i : ℕ) (a b : Term)
  | root (a : Term)

namespace Term

noncomputable def eval (V : Global cap) (σ : Fin 5 → ℝ) : Term → ℝ
  | slot i => σ i
  | lit r => if 0 < r then r else 1
  | prod a b => eval V σ a * eval V σ b
  | sum _ a b => eval V σ a + eval V σ b
  | ordered _ a b => S V (eval V σ a) (eval V σ b)
  | root a => Real.sqrt (eval V σ a)

def run : Term → Expr
  | slot i => unit (i.val+2)
  | lit r => if 0 < r then qlog r else []
  | prod a b => add a.run b.run
  | sum w a b => join w a.run b.run
  | ordered i a b => gate i a.run b.run
  | root a => scale (1/2) a.run

theorem sound {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ} (G : Good V h x φ)
    {σ : Fin 5 → ℝ} (hs : ∀ i, Est φ (unit (i.val+2)) (σ i)) (t : Term) :
    Est φ t.run (t.eval V σ) := by
  induction t with
  | slot i => exact hs i
  | lit r =>
    rw [run,eval]
    split
    next hr => exact qlog_ok G.zero hr
    next => exact Est.one φ
  | prod a b ha hb => exact ha.mul hb
  | sum w a b ha hb => exact join_ok G.zero w ha hb
  | ordered i a b ha hb => exact Rank.gate_est G i ha hb
  | root a ha =>
    refine ⟨Real.sqrt_pos.mpr ha.1,?_⟩
    rw [run,eval,value_scale,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      rightBound,Real.log_sqrt ha.1.le]
    exact (mul_le_mul_of_nonneg_left ha.2 (by norm_num : 0 ≤ (1:ℝ)/2)).trans_eq
      (by unfold rightBound; ring)

end Term
end Shannon.CapFull
