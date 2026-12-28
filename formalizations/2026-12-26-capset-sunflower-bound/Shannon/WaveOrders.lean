module

public import Shannon.SignedLine

@[expose] public section

/-!
# Common rules for inserting ordered positions

Scaling the two arguments scales the ordered comparison. For a signed
comparison, an estimate with equal arms gives a line for arbitrary
arm weights by averaging.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target

variable {T : Graph} {V : Global T}

lemma scale (V : Global T) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    S V (r*a) (r*b) = r*S V a b := by
  rw [S,S,← ordered.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

def bonus (i : Contact V) := (1-i.p)*i.v

variable {W : Global cap}

theorem equalArms {d : ℝ} (e : ∀ {a h : ℝ}, 0 < a → 0 < h → d*a+h ≤ A W a h h) :
    Line W d 0 := by
  refine ⟨⟨le_rfl,zero_le_one⟩,?_⟩
  intro a b c ha hb hc
  have hh : 0 < (b+c)/2 := by positivity
  have m := A_mix W a b c c b (1/2) (1/2) ha.le hb.le hc.le hc.le hb.le
    (by norm_num) (by norm_num) (by norm_num)
  rw [A_swap W a c b,show 1/2*b+1/2*c = (b+c)/2 by ring,
      show 1/2*c+1/2*b = (b+c)/2 by ring] at m
  linarith only [m,e ha hh]

end Shannon.Axial.Wave
