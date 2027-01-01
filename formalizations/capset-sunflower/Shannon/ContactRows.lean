module

public import Shannon.PairPrice

@[expose] public section

/-!
# Rows from supporting lines

A supporting line gives a lower bound at every point and is exact at
its contact point. Evaluating the line at another contact gives a
comparison with 1. We also apply this idea to two ternary lines by
grouping pairs of letters according to their difference.
-/

namespace Shannon.Axial
open Tensor Target Tangent

/-- A comparison that holds at every reference point. The computational
part gives the price. Its proof can use the common valuation in `M`. -/
structure Row where
  price : Book → Price
  valid : ∀ (b : Book) (M : Market), M.Valid b (price b) 1

namespace Row

/-- Apply a supporting line to `S V 2 1 ≤ capacity C3` and divide by the capacity. -/
def cap (i : ℕ) : Row where
  price b := support b i (N 2) (N 1) * b.inverse 3
  valid b M := by
    apply (((M.two b).support (M.one b) i).mul (M.gammaInv b)).mono
    rw [← div_eq_mul_inv, div_le_one (M.gamma b).pos]
    exact Target.two M.V

def tail (i : ℕ) : Row where
  price b := rest i * ratio b i * b.inverse 2 + Y b i ^ 2
  valid b M := by
    have h : M.Valid b (b.inverse 2) (Axial.tail M.V)⁻¹ := M.inverse b 2
    apply ((((M.other b i).mul (M.vratio b i)).mul h).add ((M.y b i).pow 2)).mono
    rw [← div_eq_mul_inv, ← le_sub_iff_add_le, div_le_iff₀ (M.continuation b).pos]
    linarith only [tail_step (M.t i)]

/-- One step of the exact recurrence, using the supporting line with index j. -/
def short (n j : ℕ) : Row := ⟨_, fun b M => ShortPrice.short_ok M b n j⟩

/-- Apply the supporting line at index i to the maximal point price. -/
def point (i : ℕ) : Row where
  price b := support b i (N 1) (b.direct 0) * b.inverse 0 * Price.fixed 1 2
  valid b M := by
    have z : M.Valid b (b.inverse 0) M.q⁻¹ := M.inverse b 0
    have h := (M.one b).support (M.pointCost b) i
    apply ((h.mul z).mul (M.rational b 1 2)).mono
    rw [Nat.cast_one, Nat.cast_ofNat, ← div_eq_mul_inv]
    linarith only [(div_le_iff₀ (M.pointCost b).pos).mpr M.bound]

/-- At a normalized contact, each coordinate is at most one. -/
def first (i : ℕ) : Row where
  price b := X b i
  valid b M := (M.x b i).mono (M.t i).x_le

def contact (i j : ℕ) : Row where
  price b := support b j (X b i) (Y b i)
  valid b M := ((M.x b i).support (M.y b i) j).mono (M.t i).unit.le

def uniform (j : ℕ) : Row where
  price b := triple b j (b.inverse 3) (b.inverse 3)
  valid b M :=
    (triple_ok b M j (M.gammaInv b) (M.gammaInv b)).mono (Trit.uniform M.V).le

def trit (i j : ℕ) : Row where
  price b := triple b j (TA b i) (TB b i)
  valid b M := (triple_ok b M j (M.trA b i) (M.trB b i)).mono (M.tr i).unit.le

def rare (i : ℕ) (p : Axes.Power) : Row where
  price b := Axes.power b p (TA b i) (TB b i)
  valid b M :=
    (Axes.power_ok b M p (M.trA b i) (M.trB b i)).mono (M.tr i).unit.le

/-- On each off-diagonal, average the two mixed products before
pricing the last letter. The two original weights need not agree. -/
lemma projection (M : Market) {a c d e : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    let v := (a * e + c * d) / 2
    K M.V (K M.V v v (a * d)) (K M.V v v (a * d)) (K M.V (a * d) (a * d) (c * e)) ≤
      K M.V a a c * K M.V d d e := by
  intro v
  have h := Trit.mixed M.V ha ha hc hd he
  rw [K_swap M.V (a * e) (a * d), ← K_rotate M.V (a * d) (a * e) (c * d)] at h
  apply le_trans _ h
  have t := K_balance M.V (mul_pos ha he).le (mul_pos hc hd).le (mul_pos ha hd).le
  apply ternary.mono M.V
  · intro i
    fin_cases i <;> exact ternary.nonneg M.V _
  intro i
  fin_cases i
  · exact t
  · exact t
  · exact le_rfl

def tritSquare (i j k l m : ℕ) : Row where
  price b :=
    let a := TA b i
    let c := TB b i
    let d := TA b j
    let e := TB b j
    let x := triple b k (half (a * e + c * d)) (a * d)
    let y := triple b l (a * d) (c * e)
    triple b m x y
  valid b M := by
    have a := M.trA b i
    have c := M.trB b i
    have d := M.trA b j
    have e := M.trB b j
    have x := triple_ok b M k (half_ok b M ((a.mul e).add (c.mul d))) (a.mul d)
    have y := triple_ok b M l (a.mul d) (c.mul e)
    apply (triple_ok b M m x y).mono
    apply (projection M a.pos c.pos d.pos e.pos).trans
    rw [(M.tr i).unit, (M.tr j).unit, one_mul]

end Row
end Shannon.Axial
