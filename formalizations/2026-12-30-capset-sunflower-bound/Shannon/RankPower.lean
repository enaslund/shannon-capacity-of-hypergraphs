module

public import Shannon.PairPrice

@[expose] public section

/-!
# A finite power for the weight of a rare letter

Use a power of length n+1, a supporting line and a lower bound on the
scaled root. For two exceptional letters, the supporting line occupies
the low nine bits. The next nine bits select the auxiliary contact and
the high bits give a lower bound on the intermediate square root.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

structure Power where
  n : ℕ
  line : ℕ
  root : ℕ

def single (b : Book) (n j : ℕ) (h c : Price) :=
  let d := ShortPrice.dual b n (doubleGain b) * (N (n+1) * c)
  factor b * line b j (d + mark b * h) (Price.fixed 254143 262144 * h)

def power (b : Book) (p : Power) (a c d : Price) : Price :=
  let h := a+c
  if p.n = 0 ∨ p.line < 512 then
    Price.mean p.n 1 p.root h (single b p.n p.line h d)
  else
    let q := pairBracket b ((p.line / 512) % 512) p.n (p.line % 512) h d
    Price.mean (p.n-1) 2 p.root h (Price.mean 1 1 (p.line / 262144) (N 1) q)

lemma power_ok (b : Book) (M : Market) (p : Power)
    {a c d : Price} {u v w : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    M.Valid b (power b p a c d) (K M.V u v w) := by
  have h := ha.add hc
  have hk := Trit.pos M.V ha.pos v w
  unfold power
  dsimp only
  split
  · have e := (ShortPrice.dual_ok M b p.n (doubleGain_ok b M)).mul
      ((M.num b (Nat.succ_pos p.n)).mul hd)
    have y : M.Valid b (Price.fixed 254143 262144) Wave.Two.singlePart := by
      unfold Wave.Two.singlePart
      convert M.fixed b (by decide : 0 < 254143) (by decide : 0 < 262144) using 1
    have q := (factor_ok b M).mul (line_ok b M p.line (e.add ((mark_ok b M).mul h)) (y.mul h))
    refine Price.Valid.mean (M.bounded b) h q _ (Nat.succ_pos _) hk ?_
    rw [pow_one]
    exact Wave.Two.promoted M.pointLine M.hΓ M.point 13 p.n ha.pos.le hc.pos.le h.pos hd.pos
  · rename_i e
    have hn : 0 < p.n := by omega
    obtain ⟨t,q,m⟩ := pairBracket_ok b M ((p.line / 512) % 512) p.n (p.line % 512) hn ha hc hd
    have q' := Price.Valid.mean (M.bounded b) (M.one b) q (m := 1) (n := 1) (p.line / 262144)
      (by decide) (Real.sqrt_pos.mpr q.pos) (by rw [one_pow,one_mul,pow_one,Real.sq_sqrt q.pos.le])
    refine Price.Valid.mean (M.bounded b) h q' _ (by omega) hk ?_
    rw [Real.sq_sqrt q.pos.le,show p.n-1+2 = p.n+1 by omega]
    exact m

end Shannon.Axial.Axes
