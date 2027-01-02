module

public import Shannon.Stage

@[expose] public section

/-! # One or two lists of panels for a divided letter -/

namespace Shannon.Row
open Set Alphabet Shannon.Tree

structure Tracks where
  canvas : Canvas
  first : List Item
  second : List Item

namespace Tracks
variable (T : Tracks) (A : Register) (paired : Bool)

def verify :=
  Item.verify T.canvas A paired false 0 T.first &&
  (paired || Item.verify T.canvas A false true 0 T.second)

def run :=
  if paired then Item.run A T.first
  else Item.run A T.first + Item.run A T.second

noncomputable section
variable [regime : Policy] {A paired} (D : Stage A)
variable {v u w l : ℝ}

theorem earn (mode : paired = false → regime.split) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1)
    (hf : (T.canvas.board v u).Fits D.law w l) (h : T.verify A paired) :
    D.a/(2*A.p.c.real)*(T.run A paired).due v u D.s ≤
      quote D.V (D.law.screen D.H D.F (T.canvas.r.eval v u) w l (T.canvas.last.eval v u)) := by
  have h₀ : (0:Face).eval v u ≤ 2 := by simp
  let C := T.canvas.board v u
  let r := T.canvas.r.eval v u
  let j := T.canvas.last.eval v u
  let q := quote D.V (D.law.screen D.H D.F r w l j)
  have ha : 4*D.V.val full*q ≤ 2*A.p.c.real*q := by
    apply mul_le_mul_of_nonneg_right _ (quote_bounds _ _).1
    have he : 2*D.V.val full ≤ A.p.c.real := D.context.upper
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num) D.cp),mul_comm _ (2*A.p.c.real)]
  refine le_trans ?_ ha
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true] at h
  have h₁ := Item.total (h := D.ok) D.funds hv hu hf h₀ h.1
  simp only [Face.eval_lit,Nat.cast_zero] at h₁
  cases paired with
  | true =>
    exact h₁.trans (C.total D.V D.context.aux_safe D.context.safe)
  | false =>
    have h₂ := Item.total (h := D.ok) D.funds hv hu hf h₀
      (h.2.resolve_left (by decide))
    simp only [Face.eval_lit,Nat.cast_zero] at h₂
    simp only [run,Bool.false_eq_true,ite_false,Settlement.due_add,mul_add]
    exact (add_le_add h₁ h₂).trans
      (C.both_tracks (mode rfl) D.context.aux_safe D.context.safe)

end
end Tracks
end Shannon.Row
