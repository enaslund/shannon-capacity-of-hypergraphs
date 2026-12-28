module

public import Shannon.RankPrice
public import Shannon.TritSquare

@[expose] public section

/-!
# Evaluating binary and ternary lines

A natural number picks a supporting functional. The first few codes
stand for estimates that use no contact. Every code is valid at all
positive weights, so no maximization is needed when checking the proof.
-/

namespace Shannon.Axial
open Tensor Target Tangent

variable (b : Book)

/-- The two singleton prices, the slope at zero, and the binary contacts. -/
def line (i : ℕ) (a c : Price) : Price :=
  match i with
  | 0 => a
  | 1 => c
  | 2 => c + a * Price.inverse (ref b) 5
  | j+3 => support b j a c

/-- For a ternary line the two equal weights come first. After the
five basic estimates use a ternary contact or group two letters. -/
def triple (i : ℕ) (a c : Price) : Price :=
  match i with
  | 0 => Price.direct (ref b) 3 * ((a+a+c) * Price.fixed 1 3)
  | 1 => a+a
  | 2 => a+c
  | 3 => Axes.plane b a a c
  | 4 => Axes.plane b a c a
  | j+5 =>
    let k := j/3
    if j%3 = 0 then Grid.rest tritGrid k * IA b k * a + Grid.share tritGrid k * IB b k * c
    else if j%3 = 1 then line b k (a+a) c else line b k (a+c) a

def half (a : Price) := a * Price.fixed 1 2

variable (M : Market) {a c : Price} {u v : ℝ}

lemma half_ok (h : M.Valid b a u) : M.Valid b (half a) (u/2) := by
  simpa only [half,Nat.cast_one,Nat.cast_ofNat,mul_one_div] using
    h.mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))

lemma line_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (line b i a c) (S M.V u v) := by
  unfold line
  split
  · exact ha.mono (ordered.lower M.V ![u,v] 0)
  · exact hc.mono (ordered.lower M.V ![u,v] 1)
  · have h : M.Valid b (Price.inverse (ref b) 5) (Parity.width M.V)⁻¹ := M.inverse b 5
    apply (hc.add (ha.mul h)).mono
    rw [← div_eq_mul_inv]
    exact Parity.slope_lower M.V ha.pos.le hc.pos.le
  · exact ha.support hc _

lemma triple_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (triple b i a c) (K M.V u u v) := by
  have e := Trit.rotate M.V ha.pos ha.pos hc.pos
  have f := Trit.group M.V ha.pos hc.pos ha.pos
  rw [e] at f
  unfold triple
  split
  · have h := ((ha.add ha).add hc).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 3))
    rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at h
    exact ((M.gamma b).mul h).mono (Trit.plane M.V ha.pos ha.pos hc.pos)
  · exact (ha.add ha).mono (by rw [← two_mul]; exact K_lower M.V u v ha.pos.le)
  · exact (ha.add hc).mono ((show u+v ≤ S M.V (u+v) u from
      ordered.lower M.V ![u+v,u] 0).trans f)
  · exact Axes.plane_ok b M ha ha hc
  · rw [← e]
    exact Axes.plane_ok b M ha hc ha
  next j =>
    dsimp only
    split
    · have h := (M.tr (j/3)).line ha.pos.le hc.pos.le
      simp only [div_eq_mul_inv] at h
      exact ((((M.trOther b _).mul (M.ia b _)).mul ha).add
        (((M.trWeight b _).mul (M.ib b _)).mul hc)).mono h
    split
    · exact (line_ok b M _ (ha.add ha) hc).mono (Trit.group M.V ha.pos ha.pos hc.pos)
    · exact (line_ok b M _ (ha.add hc) ha).mono f

end Shannon.Axial
