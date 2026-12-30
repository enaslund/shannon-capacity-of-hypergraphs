module

public import Shannon.FlowerGates

@[expose] public section

/-! # Comparisons of contacts and the primary scalar bounds -/

namespace Shannon.Flower.Wide
open Tensor Target

inductive Basic where
  | bound (g : Kind) (i j : ℕ) (upper : Bool)
  | compare (g : Kind) (i c : ℕ)
  | complete (i : ℕ)
  | unit (k : ℕ)
  | signed (k : ℕ)
  | odd (k : ℕ)
  | even (k : ℕ)
  | five (k : ℕ)

def Basic.price (b : Book) : Basic → Quote
  | .bound g i j upper =>
    let l := Fin.ofNat g.size j
    if upper then b.atPoint i g l else b.coeff i g l
  | .compare g i c => b.compare i g c
  | .complete i => b.complete i
  | .unit k => b.sun k 1 1 * b.inv 3
  | .signed k => b.tri k 1 1 1 * b.inv 2
  | .odd k => b.house k 6 1 10 10 * b.inv 0
  | .even k => b.sun k (5*b.point 2) (b.point 4) * b.inv 1
  | .five k => b.sun k (b.point 6) (b.point 5) * b.inv 4

namespace Panel
variable {b : Book} (M : Panel b)

lemma sigma : M.L (b.point 3) (S M.V 1 1) := M.direct 3
lemma u : M.L (b.point 2) (A M.V 1 1 1) := M.direct 2
lemma p : M.L (b.point 0) (Mask.P M.V) := M.direct 0
lemma q : M.L (b.point 1) (Mask.Q M.V) := M.direct 1
lemma fiveBlock : M.L (b.point 4) (Mask.B M.V) := M.direct 4
lemma pairs : M.L (b.point 5) (Mask.W M.V) := M.direct 5
lemma oddBlock : M.L (b.point 6) (Mask.G M.V) := M.direct 6

lemma pay_block (i : ℕ) {q : Quote} {r : ℝ} (hq : M.L q r) (h : r ≤ M.coord i) :
    M.L (q * b.inv i) 1 := by
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) (M.range i).1
  exact (hq.mul (M.inverse i)).mono ((mul_inv_le_iff₀ hp).mpr (by rwa [one_mul]))

theorem basic (a : Basic) : M.L (Basic.price b a) 1 := by
  cases a with
  | bound g i j upper =>
    cases upper
    · exact M.coeff_le i g _
    · exact M.point_le i g _
  | compare g i c => exact M.compare i g c
  | complete i => exact M.complete i
  | unit k => exact M.pay_block 3 (M.sun k M.one M.one) le_rfl
  | signed k => exact M.pay_block 2 (M.tri k M.one M.one M.one) le_rfl
  | odd k => exact M.pay_block 0 (M.house k M.six M.one M.ten M.ten) (Mask.p_odd M.V)
  | even k => exact M.pay_block 1 (M.sun k (M.mul M.five M.u) M.fiveBlock) (Mask.p_even M.V)
  | five k => exact M.pay_block 4 (M.sun k M.oddBlock M.pairs) (Mask.p_five M.V)

end Panel
end Shannon.Flower.Wide
