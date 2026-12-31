module

public import Shannon.CrownPolynomial
public import Shannon.AxialPrices
public import Shannon.RootPrice

@[expose] public section

/-!
# Integer prices for the one-tip graph

The recipe specifies the three ordered contacts, a list of supporting
lines, and two rounded roots. The degree is j+1 and the length is
k+j+1. Both roots are checked by integer powers.
-/

namespace Shannon.Axial.Crown
open Tensor Target Tangent
open Layer.Crown (Q)

structure Recipe where
  t : ℕ
  u : ℕ
  v : ℕ
  k : ℕ
  j : ℕ
  lines : List ℕ
  first : ℕ
  root : ℕ

variable (b : Book) (r : Recipe)

def l (i : ℕ) := r.lines[i]?.getD 0

def star (z d : Price) : ℕ → Price
  | 0 => z
  | 1 => support b (l r 0) z d
  | 2 =>
    let a := z*Y b r.u + d*(X b r.u*X b r.v)
    let c := d*(Y b r.u*X b r.v) + d*X b r.u
    let e := d*(X b r.u*Y b r.v) + d*Y b r.u
    support b (l r 3) (support b (l r 2) (support b (l r 1) a c) e) (d*(Y b r.u*Y b r.v))
  | i+3 => support b (l r (i+4)) (star z d (i+2)) d

def rate := share r.t * Price.fixed 29296 100000
def miss := rest r.t + share r.t * Price.fixed 70704 100000

def poly (a z d : Price) (n : ℕ) : ℕ → Price
  | 0 => N 1
  | j+1 => a * poly a z d n j +
      N (Nat.fast_choose n (j+1)) * rate r * (rate r*z)^j * star b r z d (j+1)

def bill (h z d : Price) :=
  let a := h + miss r * z
  let p := poly b r a z d (r.k + (r.j+1)) (r.j+1)
  let c := Price.direct (ref b) 3 * Price.fixed 1 3 * (rest r.t * IY b r.t * p)
  Price.mean r.k (r.j+1) r.root a (Price.mean r.j 1 r.first (N 1) c)

variable (M : Market) {h z d a : Price} {h' z' d' a' : ℝ}

private lemma star_ok (hz : M.Valid b z z') (hd : M.Valid b d d') (i : ℕ) :
    M.Valid b (star b r z d i) (Layer.Crown.price (M.t r.u) (M.t r.v) z' d' i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
  match i with
  | 0 => exact hz
  | 1 => exact hz.support hd _
  | 2 =>
    have x := M.x b r.u
    have y := M.y b r.u
    have s := M.x b r.v
    have t := M.y b r.v
    have A := (hz.mul y).add (hd.mul (x.mul s))
    have C := (hd.mul (y.mul s)).add (hd.mul x)
    have E := (hd.mul (x.mul t)).add (hd.mul y)
    exact (((A.support C (l r 1)).support E (l r 2)).support
      (hd.mul (y.mul t)) (l r 3)).mono (le_max_right _ _)
  | j+3 => exact (ih (j+2) (by omega)).support hd (l r (j+4))

private lemma rate_ok : M.Valid b (rate r) (Layer.Crown.rate (M.t r.t)) := by
  have e := (M.weight b r.t).mul (M.fixed b (by decide : 0 < 29296) (by decide : 0 < 100000))
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at e
  exact e

private lemma miss_ok : M.Valid b (miss r) (1-Layer.Crown.rate (M.t r.t)) := by
  have e := (M.other b r.t).add
    ((M.weight b r.t).mul (M.fixed b (by decide : 0 < 70704) (by decide : 0 < 100000)))
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at e
  exact e.mono (le_of_eq (by unfold Layer.Crown.rate; ring))

private lemma poly_ok (ha : M.Valid b a a') (hz : M.Valid b z z') (hd : M.Valid b d d')
    {n j : ℕ} (hj : j ≤ n) :
    M.Valid b (poly b r a z d n j)
      (Layer.Crown.poly a' z' (Layer.Crown.rate (M.t r.t))
        (Layer.Crown.price (M.t r.u) (M.t r.v) z' d') n j) := by
  induction j with
  | zero => exact M.one b
  | succ j ih =>
    have p := rate_ok b r M
    rw [poly,Layer.Crown.poly,Nat.fast_choose,← Nat.choose_eq_descFactorial_div_factorial]
    exact (ha.mul (ih (by omega))).add ((((M.num b (Nat.choose_pos hj)).mul p).mul
      ((p.mul hz).pow j)).mul (star_ok b r M hz hd _))

private lemma root {a c : Price} {x y w : ℝ} (ha : M.Valid b a x)
    (hc : M.Valid b c y) (hw : 0 < w) (e : x^r.k * y ≤ w^(r.k+(r.j+1))) :
    M.Valid b (Price.mean r.k (r.j+1) r.root a (Price.mean r.j 1 r.first (N 1) c)) w := by
  let s := Real.exp (Real.log y / ((r.j+1 : ℕ) : ℝ))
  have hs : 0 < s := Real.exp_pos _
  have eq : s^(r.j+1) = y := by
    rw [show s = _ from rfl,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),Real.exp_log hc.pos]
  have ht : M.Valid b (Price.mean r.j 1 r.first (N 1) c) s :=
    Price.Valid.mean (M.bounded b) (M.one b) hc _ (Nat.succ_pos _) hs (by simp [eq])
  exact Price.Valid.mean (M.bounded b) ha ht _ (by omega) hw (by rwa [eq])

theorem bill_ok {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hh : M.Valid b h (x+y)) (hz : M.Valid b z z') (hd : M.Valid b d d') :
    M.Valid b (bill b r h z d) (Q M.V x y z' d') := by
  have A := hh.add ((miss_ok b r M).mul hz)
  have B := (M.other b r.t).mul (M.iy b r.t)
  have C := (M.gamma b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 3))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at C
  rw [← div_eq_mul_inv] at B
  have H := poly_ok b r M A hz hd (Nat.le_add_left (r.j+1) r.k)
  exact root b r M A (C.mul (B.mul H)) (hx.trans_le (Layer.Crown.tip.lower M.V ![x,y,z',d'] 0))
    (Layer.Crown.truncated (M.t r.t) (M.t r.u) (M.t r.v) _ _ hx hy hz.pos hd.pos)

end Shannon.Axial.Crown
