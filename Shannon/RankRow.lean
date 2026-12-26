module

public import Shannon.Seven
public import Shannon.RankBase

@[expose] public section

namespace Shannon

open Tensor Target

namespace Ledger
namespace Rank

variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

lemma gate_est {a b : ℝ} {e f : Expr} (G : Good V h x φ) (i : ℕ)
    (A : Est φ e a) (B : Est φ f b) : Est φ (gate i e f) (S V a b) := by
  rw [ordered_value V _ _ B.1]
  exact Est.gate G i A B

end Rank
end Ledger
end Shannon
