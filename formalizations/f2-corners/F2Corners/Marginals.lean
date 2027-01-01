module

public import F2Corners.Verification

/-!
# Joint and marginal entropy bounds

For each projection, the kernel computes a weighted sum of binary
logarithms rounded down. `enclosure` transfers these integer identities
to intervals for the real entropies.
-/

@[expose] public section
namespace F2Corners.Certificate

open Histogram

set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem mass : sum rows weight = 100000000 := by decide +kernel

private theorem small : sum rows weight < radix := by rw [mass]; decide

def Interval (h : ℝ) (q : ℕ) :=
  let n : ℝ := 100000000
  let k : ℝ := 29219988535715
  Log.factor * h + q ≤ n * k + 2 * n ∧ n * k - 2 * n ≤ Log.factor * h + q

private theorem enclose {T : Type} [Fintype T] (p : Pos rows weight → T)
    {q : ℕ} (h : charge p = q) : Interval (entropy p) q := by
  have v := enclosure p
  have e : Log.estimate 100000000 = 29219988535715 := by decide +kernel
  simpa only [Interval, card_pos, mass, e, h, Nat.cast_ofNat] using v

private theorem marginal {T : Type} [Fintype T] (g : Triple Sym → T)
    (e : T → ℕ) (he : Function.Injective e) {q : ℕ}
    (h : bill rows weight (e ∘ g ∘ row) = q) : Interval (entropy (g ∘ word rows)) q :=
  enclose _ ((charge_bill rows weight (g ∘ row) e he small).trans h)

theorem joint : Interval (entropy (word rows)) 2120516652870939325113 :=
  enclose _ ((charge_joint rows weight row distinct_rows).trans (by decide +kernel))

theorem bound_x :
    Interval (entropy (x ∘ word rows)) 2490006647146158442170 :=
  marginal x Fin.val Fin.val_injective (by decide +kernel)

theorem bound_y :
    Interval (entropy (y ∘ word rows)) 2489633073928839580948 :=
  marginal y Fin.val Fin.val_injective (by decide +kernel)

theorem bound_z :
    Interval (entropy (z ∘ word rows)) 2468409499788501946148 :=
  marginal z Fin.val Fin.val_injective (by decide +kernel)

theorem bound_yz :
    Interval (entropy (yz ∘ word rows)) 2120809338162256936022 :=
  marginal yz index index_inj (by decide +kernel)

theorem bound_xz :
    Interval (entropy (xz ∘ word rows)) 2120962152091798214628 :=
  marginal xz index index_inj (by decide +kernel)

theorem bound_xy :
    Interval (entropy (xy ∘ word rows)) 2120881148973657410585 :=
  marginal xy index index_inj (by decide +kernel)

theorem bound_by :
    Interval (entropy (low ∘ pigment ∘ y ∘ word rows)) 2812131740955050977159 :=
  marginal (low ∘ pigment ∘ y) ZMod.val (ZMod.val_injective 2) (by decide +kernel)

theorem bound_cz :
    Interval (entropy (pigment ∘ z ∘ word rows)) 2492449448592768757890 :=
  marginal (pigment ∘ z) colorIndex colorIndex_inj (by decide +kernel)

theorem bound_bz :
    Interval (entropy (low ∘ pigment ∘ z ∘ word rows)) 2821530561221187826350 :=
  marginal (low ∘ pigment ∘ z) ZMod.val (ZMod.val_injective 2) (by decide +kernel)

end F2Corners.Certificate
