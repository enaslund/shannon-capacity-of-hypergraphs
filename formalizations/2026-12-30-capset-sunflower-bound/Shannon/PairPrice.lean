module

public import Shannon.ReturnPrice
public import Shannon.LinePrice
public import Shannon.CrossPower
public import Shannon.RootPrice

@[expose] public section

/-!
# Pricing words with two exceptional coordinates

The bracket has degree two, so its square root enters the weighted
mean with multiplicity two.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent Layer.Active.Chain.Cross

def factor (b : Book) := Price.direct (ref b) 3 * Price.fixed 1 3

def adjust (b : Book) (i : ℕ) := Price.fixed 15 16 + Price.fixed 1 16 * X b i
def retain (b : Book) (i : ℕ) := Price.fixed 3969 4096 + Y b i * Price.fixed 127 4096

def pairs (b : Book) (i n : ℕ) (c : Price) :=
  slope b * fraction b * Y b i * Price.fixed 961 65536 *
    (N n * N (n+1) * Price.fixed 1 2 * (c*c))

def pairBracket (b : Book) (i n j : ℕ) (h c : Price) :=
  let d := ShortPrice.dual b n (doubleGain b) * (N (n+1) * c)
  factor b * line b j
    ((d * adjust b i + mark b * h * X b i) * h)
    (retain b i * (h*h) + pairs b i n c)

variable (b : Book) (M : Market)

lemma factor_ok : M.Valid b (factor b) (capacity C3/3) := by
  have p := (M.gamma b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 3))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at p
  exact p

lemma adjust_ok (i : ℕ) : M.Valid b (adjust b i) (uncut (M.t i)) := by
  simpa [adjust,uncut] using (M.fixed b (by decide : 0 < 15) (by decide : 0 < 16)).add
    ((M.fixed b (by decide : 0 < 1) (by decide : 0 < 16)).mul (M.x b i))

lemma retain_ok (i : ℕ) : M.Valid b (retain b i) (base (M.t i)) := by
  simpa [retain,base,div_eq_mul_inv] using (M.fixed b (by decide : 0 < 3969) (by decide : 0 < 4096)).add
    ((M.y b i).mul (M.fixed b (by decide : 0 < 127) (by decide : 0 < 4096)))

noncomputable def rateAt (M : Market) :=
  Wave.retained (rate M.V) (Wave.score M.V M.q) (M.t 274).v

lemma pairs_ok (i n : ℕ) (hn : 0 < n) {c : Price} {w : ℝ} (hc : M.Valid b c w) :
    M.Valid b (pairs b i n c)
      (Layer.Active.Chain.Cross.extra (M.t i) (rateAt M) (Wave.slope (rateAt M)) *
        (n*(n+1:ℝ)/2*w^2)) := by
  have a := ((M.gamma b).mul (fraction_ok b M)).mul
    (M.fixed b (by decide : 0 < 1000000) (by decide : 0 < 8154846))
  have z : M.Valid b (slope b) (Wave.slope (rateAt M)) := by
    unfold slope Wave.slope rateAt
    convert a using 1
    norm_num
    ring
  have p := ((z.mul (fraction_ok b M)).mul (M.y b i)).mul
    (M.fixed b (by decide : 0 < 961) (by decide : 0 < 65536))
  have q := (((M.num b hn).mul (M.num b (Nat.succ_pos n))).mul
    (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))).mul (hc.mul hc)
  simp only [Nat.cast_one,Nat.cast_ofNat,mul_one_div,← sq] at p q
  rw [Nat.cast_succ n] at q
  exact p.mul q

lemma pairBracket_ok (i n j : ℕ) (hn : 0 < n) {a c d : Price} {u v w : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) (hd : M.Valid b d w) :
    ∃ t, M.Valid b (pairBracket b i n j (a+c) d) t ∧
      (u+v)^(n-1)*t ≤ K M.V u v w ^ (n+1) := by
  have e := (ShortPrice.dual_ok M b n (doubleGain_ok b M)).mul
    ((M.num b (Nat.succ_pos n)).mul hd)
  have h := ha.add hc
  have x := ((e.mul (adjust_ok b M i)).add (((mark_ok b M).mul h).mul (M.x b i))).mul h
  have y := ((retain_ok b M i).mul (h.mul h)).add (pairs_ok b M i n hn hd)
  refine ⟨_,(factor_ok b M).mul (line_ok b M j x y),?_⟩
  rw [← sq (u+v)]
  exact Wave.Two.extended M.anchor (M.t i) M.pointLine M.hΓ M.point 13 n hn
    ha.pos.le hc.pos.le (add_pos ha.pos hc.pos) hd.pos

end Shannon.Axial.Axes
