module

public import Shannon.Point

@[expose] public section

/-! # The lower fractions from the prescribed row in each dimension -/

noncomputable section
namespace Shannon.Layer
open Tensor Target
variable {T : Graph}

/-- A lower estimate for the expected value retained by a common row
nonzero on the upper space, per unit mass before testing. -/
def activePrice (V : Global T) (q : ℝ) : ℕ → ℝ
  | 0 => 1/2
  | 1 => A V 12 (24+12*q) (24+12*q) / 96
  | b+2 =>
      let x : ℝ := 1/2^(b+2)
      let t := (1-x)*(1+x/2)*activePrice V q (b+1)
      A V ((1-x)*x^2/2) t t + x^3/2

end Shannon.Layer
