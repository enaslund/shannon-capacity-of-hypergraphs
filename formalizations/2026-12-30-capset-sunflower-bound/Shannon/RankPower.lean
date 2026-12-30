module

public import Shannon.LinePrice
public import Shannon.RootPrice

@[expose] public section

/-!
# A finite power for the weight of a rare letter

Retain the binary words and the one-exception words in a power of
the ternary line. Each use may choose its own length and supporting
line. The last field is an integer lower bound on the scaled root.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

structure Power where
  n : ℕ
  line : ℕ
  root : ℕ

def power (b : Book) (p : Power) (a c d : Price) : Price :=
  let h := a+c
  let t := fraction b * (N (p.n+1) * d)
  Price.mean p.n 1 p.root h
    (Price.direct (ref b) 3 * Price.fixed 1 3 * line b p.line t h)

lemma power_ok (b : Book) (M : Market) (p : Power)
    {a c d : Price} {u v w : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    M.Valid b (power b p a c d) (K M.V u v w) := by
  have t := (fraction_ok b M).mul ((M.num b (Nat.succ_pos p.n)).mul hd)
  have l := line_ok b M p.line t (ha.add hc)
  have g := (M.gamma b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 3))
  refine Price.Valid.mean (M.bounded b) (ha.add hc) (g.mul l) _ (Nat.succ_pos _) (Trit.pos _ ha.pos v w) ?_
  rw [pow_one,Nat.cast_one,mul_one_div]
  exact Wave.terminal M.anchor (by linarith [M.lo]) M.hi M.point p.n
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos

end Shannon.Axial.Axes
