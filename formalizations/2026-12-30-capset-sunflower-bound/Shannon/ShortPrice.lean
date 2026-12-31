module

public import Shannon.AxialPrices
public import Shannon.ShortCoefficient
public import Shannon.ChainPower
public import Shannon.TwinPower

@[expose] public section

/-!
# A price for the finite gain

Use Horner's rule on the thirteen increments. A coefficient smaller
than the fixed-point unit may be dropped since every term is nonnegative.
-/

namespace Shannon.Axial.ShortPrice
open Tensor Target Tangent Layer.Active.Short

def constant (i j : ℕ) : Option Price :=
  let c := Price.fixed i j
  if 0 < c.ref then some c else .none

def add : Option Price → Option Price → Option Price
  | some x, some y => some (x+y)
  | some x, .none => some x
  | .none, y => y

def times (x : Price) (p : Option Price) := p.map (x * ·)

def slope (b : Book) := rest 199 * IY b 199

def terms (b : Book) (n : ℕ) : ℕ → ℕ → Option Price
  | 0, _ => .none
  | j+1, k => add (constant (stepNum k n) (stepDen k n))
      (times (slope b * Price.fixed 1 2) (terms b n j (2*k)))

def polynomial (b : Book) (n k : ℕ) :=
  add (constant (startNum k n) (startDen k n)) (times (slope b) (terms b n 13 k))

def scale (b : Book) := Price.fixed 25 64 * Price.inverse (ref b) 0

def factor (b : Book) :=
  Price.fixed 12759817 13260000 * (Price.fixed 84 1000 *
    (Price.fixed 34 100 + Price.fixed 66 100 * Price.direct (ref b) 1)) * scale b

def improve (b : Book) (n : ℕ) (x : Price) :=
  match polynomial b n 4 with
  | .none => x
  | some z => x + factor b*z

variable {M : Market} {b : Book} {x y : Price} {p r : Option Price} {v w : ℝ}

private def Good (M : Market) (b : Book) (p : Option Price) (v : ℝ) :=
  0 ≤ v ∧ ∀ x, p = some x → M.Valid b x v

private lemma Good.add (h : Good M b p v) (l : Good M b r w) :
    Good M b (add p r) (v+w) := by
  refine ⟨add_nonneg h.1 l.1,?_⟩
  rintro z e
  cases p <;> cases r <;> simp only [add,Option.some.injEq] at e
  · contradiction
  · exact (l.2 _ (congrArg some e)).mono (le_add_of_nonneg_left h.1)
  · exact (h.2 _ (congrArg some e)).mono (le_add_of_nonneg_right l.1)
  · subst z; exact (h.2 _ rfl).add (l.2 _ rfl)

private lemma Good.times (h : Good M b p v) (l : M.Valid b x w) :
    Good M b (times x p) (w*v) := by
  refine ⟨mul_nonneg l.pos.le h.1,?_⟩
  rintro z e
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp e
  exact l.mul (h.2 _ ha)

private lemma good_fixed (M : Market) (b : Book) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    Good M b (constant i j) ((i:ℝ)/j) := by
  refine ⟨by positivity,fun x e => ?_⟩
  dsimp only [constant] at e
  split at e
  · rename_i h
    cases e
    exact M.fixed b (by by_contra! e; simp [Nat.eq_zero_of_le_zero e,Price.fixed] at h) hj
  · contradiction

variable (M b)

private lemma slope_ok : M.Valid b (slope b) (M.t 199).right := by
  rw [Contact.right,div_eq_mul_inv]
  exact (M.other b _).mul (M.iy b _)

private lemma terms_ok (n j d : ℕ) :
    Good M b (terms b n j (2^d)) (more (M.t 199).right j (1/2^d) n) := by
  induction j generalizing d with
  | zero => exact ⟨le_rfl,fun _ e => by contradiction⟩
  | succ j ih =>
    have p := good_fixed M b (stepNum (2^d) n)
      (by unfold stepDen; positivity : 0 < stepDen (2^d) n)
    rw [step_eq] at p
    have u := (slope_ok M b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))
    rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at u
    have t := ih (d+1)
    rw [pow_succ' (2:ℕ),pow_succ (2:ℝ),div_mul_eq_div_div] at t
    exact p.add (t.times u)

private lemma polynomial_ok (n d : ℕ) :
    Good M b (polynomial b n (2^d)) (series (M.t 199).right 13 (1/2^d) n) := by
  have h := good_fixed M b (startNum (2^d) n)
    (by unfold startDen; positivity : 0 < startDen (2^d) n)
  rw [start_eq] at h
  exact h.add ((terms_ok M b n 13 d).times (slope_ok M b))

private lemma scale_ok : M.Valid b (scale b) (budget M.q) := by
  have p : M.Valid b (Price.inverse (ref b) 0) M.q⁻¹ := M.inverse b 0
  unfold scale budget
  convert (M.fixed b (by decide : 0 < 25) (by decide : 0 < 64)).mul p using 1

private lemma factor_ok :
    M.Valid b (factor b) (12759817/13260000*Wave.shortBonus M.V*budget M.q) := by
  have t := (M.fixed b (by decide : 0 < 34) (by decide : 0 < 100)).add
    ((M.fixed b (by decide : 0 < 66) (by decide : 0 < 100)).mul (M.coeff b))
  have u := (M.fixed b (by decide : 0 < 84) (by decide : 0 < 1000)).mul t
  have a := ((M.fixed b (by decide : 0 < 12759817) (by decide : 0 < 13260000)).mul u).mul
    (scale_ok M b)
  unfold Wave.shortBonus factor
  convert a using 1
  norm_num

theorem improve_ok (n : ℕ) (h : M.Valid b x (Wave.ordinaryPart M.V (Wave.score M.V M.q))) :
    M.Valid b (improve b n x) (Wave.ordinaryGain M.V M.q (M.t 199).right 13 n) := by
  have p := polynomial_ok M b n 2
  rw [show (2:ℝ)^2=4 by norm_num] at p
  have f := factor_ok M b
  unfold improve
  split
  · exact h.mono (le_add_of_nonneg_right (mul_nonneg f.pos.le p.1))
  · rename_i e; exact h.add (f.mul (p.2 _ e))

def dualFactor (b : Book) :=
  Price.fixed 2874699108440523 2990671627550720 *
    (Price.fixed 34 100 + Price.fixed 66 100 * Price.direct (ref b) 1) * scale b

def combined (b : Book) (n : ℕ) :=
  add (times (Price.fixed 7749 100000) (polynomial b n 4))
    (times (Price.fixed 630 100000) (polynomial b n 8))

def dual (b : Book) (n : ℕ) (x : Price) :=
  match combined b n with
  | .none => x
  | some z => x + dualFactor b*z

private lemma dualFactor_ok :
    M.Valid b (dualFactor b) (2874699108440523/2990671627550720*(0.34+0.66*rate M.V)*budget M.q) := by
  have t := (M.fixed b (by decide : 0 < 34) (by decide : 0 < 100)).add
    ((M.fixed b (by decide : 0 < 66) (by decide : 0 < 100)).mul (M.coeff b))
  have a := ((M.fixed b (by decide : 0 < 2874699108440523) (by decide : 0 < 2990671627550720)).mul t).mul
    (scale_ok M b)
  unfold dualFactor
  convert a using 1
  norm_num

private lemma combined_ok (n : ℕ) : Good M b (combined b n)
    (0.07749*series (M.t 199).right 13 (1/4) n + 0.00630*series (M.t 199).right 13 (1/8) n) := by
  have p := (polynomial_ok M b n 2).times
    (M.fixed b (by decide : 0 < 7749) (by decide : 0 < 100000))
  have q := (polynomial_ok M b n 3).times
    (M.fixed b (by decide : 0 < 630) (by decide : 0 < 100000))
  unfold combined
  convert p.add q using 1
  norm_num

theorem dual_ok (n : ℕ) (h : M.Valid b x (Wave.Two.ordinaryPart M.V (Wave.blend M.V M.q))) :
    M.Valid b (dual b n x) (Wave.Two.ordinaryGain M.V M.q (M.t 199).right 13 n) := by
  have p := combined_ok M b n
  have f := dualFactor_ok M b
  unfold dual
  split
  · exact h.mono (le_add_of_nonneg_right (mul_nonneg f.pos.le p.1))
  · rename_i e; exact h.add (f.mul (p.2 _ e))

end Shannon.Axial.ShortPrice
