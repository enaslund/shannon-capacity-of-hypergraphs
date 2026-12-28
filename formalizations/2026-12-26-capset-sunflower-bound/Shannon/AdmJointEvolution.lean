module

public import Shannon.AdmJointStep

@[expose] public section

/-!
# Taylor estimates with a joint class

Linearity in the growing state turns one Euler step into a shift of the
payoff sequence. Applying Pascal's identity and then taking the same
binomial limit as for a single block gives a bound for any degree.
-/

noncomputable section
namespace Shannon.Adm.Partition.JointData

open Tensor Region AdmEvolution AdmEvolution.Driver

variable {V : Global adm} {d : JointData ℝ} {t : Bool} {x : Four ℝ}
  {w y : Tr ℝ} {h : ℝ} {α β : Type} {D : Host α} {E : Host β}
  {π : α → Sign} {ρ : β → Sign}

lemma speed_advance (d : JointData ℝ) (t : Bool) (y : Tr ℝ) (x : Four ℝ) (h : ℝ)
    (z : Four ℝ) :
    d.speed t y (advance x h z) = advance (d.speed t y x) h (d.speed t y z) := by
  cases t <;> simp only [speed,Bool.false_eq_true,ite_false,ite_true,advance,three,odd,head,
    Four.mk.injEq] <;> split_ands <;> ring

lemma finish_advance (d : JointData ℝ) (y : Tr ℝ) (x : Four ℝ) (h : ℝ) (z : Four ℝ) :
    d.finish y (advance x h z) = d.finish y x + h * d.finish y z := by
  simp only [finish,three,odd,head,advance]
  ring

lemma iter_step (d : JointData ℝ) (t : Bool) (y : Tr ℝ) (x : Four ℝ) (h : ℝ) (j : ℕ) :
    (d.speed t y)^[j] (d.step t y x h) =
      advance ((d.speed t y)^[j] x) h ((d.speed t y)^[j+1] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,speed_advance]
    simp only [Function.iterate_succ_apply']

def payoff (d : JointData ℝ) (t : Bool) (y : Tr ℝ) (x : Four ℝ) (j : ℕ) :=
  d.finish y ((d.speed t y)^[j] x)

lemma Valid.payoff_nn (g : Valid V d) (t : Bool) (hx : N4 x) (hy : N3 y) (j : ℕ) :
    0 ≤ d.payoff t y x j := by
  refine g.finish_nn ?_ hy
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact g.speed_nn t ih hy

lemma Valid.binomial (g : Valid V d) (t : Bool) (hh : 0 ≤ h) (hx : N4 x) (hy : N3 y)
    (r : Block V D π (head x)) (s : Block V E ρ y) (j : Joint V D E π ρ x.d)
    {b c : ℝ} (hd : Costs V D b) (he : Costs V E c) (k n : ℕ) :
    pascalSum (d.payoff t y x) h k n ≤ A V 1 (h*d.u) (h*d.v) ^ n * (b*c) := by
  induction n generalizing α x b with
  | zero =>
    rw [pascal_begin,pow_zero,one_mul]
    exact g.finish_le hx hy r s j hd he
  | succ n ih =>
    let F := ground Target.signed (vec (d.unitStep h))
    obtain ⟨p,r',j'⟩ : ∃ p, Block V (cross D F) p (head (d.step t y x h)) ∧
        Joint V (cross D F) E p ρ (d.step t y x h).d := by
      cases t
      · exact ⟨_,g.compose hx hy hh r s j⟩
      · exact ⟨_,g.rotate hx hy hh r s j⟩
    have hf : Costs V F (A V 1 (h*d.u) (h*d.v)) :=
      ground_cost V Target.signed (g.unit_nonneg hh).vec ⟨0,zero_lt_one⟩
    refine le_trans ?_ ((ih (g.step_nn t hx hy hh) r' j' (hd.cross hf)).trans ?_)
    · apply pascal_step hh (g.payoff_nn t hx hy (k+1))
      intro i
      simp only [payoff,iter_step,finish_advance]
    exact le_of_eq (by ring)

lemma Valid.discount_series (g : Valid V d) (t : Bool) (hw : N3 w) (hy : N3 y)
    {b c : ℝ} (hd : Costs V (ground Target.signed (vec w)) b)
    (he : Costs V (ground Target.signed (vec y)) c)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Real.exp (-s) * series (d.payoff t y (d.seed w y)) s k ≤ b*c := by
  have hp {p : ℝ} {D : Host Sign} (u : Costs V D p) : 0 < p := by
    obtain ⟨G,hG,_⟩ := u
    exact (V.pos G).trans_le hG
  have r := block_ground V hw.vec
  have l := block_ground V hy.vec
  have h : series (d.payoff t y (d.seed w y)) s k ≤ Real.exp s * (b*c) :=
    g.driver.series_le (mul_pos (hp hd) (hp he))
      (fun hh => g.binomial t hh (g.seed_nn hw hy) hy r l (g.seed_joint hw hy r l) hd he k) hs
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end Shannon.Adm.Partition.JointData
