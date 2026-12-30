module

public import Shannon.FlowerLetters

@[expose] public section

/-!
# Prices for a matching and a tagged corner in the four-position block
-/

noncomputable section
namespace Shannon.Flower.Wide
open Tensor Target

variable {T : Graph} (V : Global T)

def bridge (t w u : ℝ) :=
  let d := S V (t*w*(1+u)) (w+1+t*u)
  S V d (t + u*S V w 1)

def cornerTag (t w a b c d : ℝ) :=
  let r := S V (t*w*b+t*c) (t*b+w*a*S V t 1)
  S V (w*d*S V t 1) (S V r (t*a+w*b))

end Shannon.Flower.Wide
