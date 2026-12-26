module

public import Shannon.Gates

@[expose] public section

/-!
# Local products used by a return row

The input is a lower estimate for the log of a positive parameter X.
A local product returns such an estimate for the signed price A(12,X,X).
The same program must work for every value of the auxiliary variable
at key seven, which is eliminated only after the outer product.
-/

namespace Shannon.Ledger

open Tensor Target

abbrev Local := Expr → Expr

def Local.Sound (V : Global cap) (h x : ℝ → ℝ) (run : Local) : Prop :=
  ∀ (φ : ℕ → ℝ) (X : ℝ) (e : Expr), Good V h x φ → Est φ e X → Est φ (run e) (A V 12 X X)

end Shannon.Ledger
