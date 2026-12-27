module

public import Shannon.ContactPrices
public import Shannon.AxialIteration
public import Shannon.AxialRank
public import Shannon.TerminalPrice
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Evaluating products and ordered sums at supporting points

All rows use a single valuation, its point fraction, the first signed
value, the two continuation coefficients and the same contacts.
-/

namespace Shannon.Axial
open Tensor Target Tangent

/-- Frequencies in thousandths, in the order used by the certificate. -/
def samples : List ℕ :=
  [20, 24, 30, 32, 35, 40, 44, 50, 55, 58, 60, 65, 70, 77,
   80, 90, 100, 110, 113, 117, 120, 125, 130, 135, 140, 145, 150, 153,
   160, 170, 172, 180, 188, 190, 195, 200, 201, 213, 220, 240, 260, 290,
   320, 340, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358,
   359, 360, 361, 362, 363, 364, 365, 366, 367, 370, 375, 380, 385, 390,
   395, 400, 405, 410, 415, 420, 425, 430, 435, 436, 437, 438, 439, 440,
   441, 442, 443, 444, 445, 446, 447, 448, 450, 451, 470, 500, 600, 607,
   609, 610, 611, 612, 614, 615, 616, 617, 618, 620, 623, 625, 630, 635,
   640, 645, 650, 660, 670, 680, 700, 720, 750, 780, 800, 820, 840, 850,
   860, 870, 880, 890, 900, 905, 910, 915, 920, 925, 930, 935, 940, 945,
   950, 955, 960, 965, 970, 975, 980, 983, 985, 987, 990, 993, 995, 997,
   998, 999]

abbrev grid := samples.map (· * 1000000)
abbrev tick := Grid.tick grid
abbrev share := Grid.share grid
abbrev rest := Grid.rest grid
abbrev support := Grid.support grid

noncomputable section

def extra (V : Global cap) (q : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => rate V
  | 2 => tail V
  | 3 => capacity C3
  | _+4 => gateValue V q

structure Market extends Panel cap grid where
  q : ℝ
  lo : 1/2 ≤ q
  hi : q ≤ 1
  bound : S V 1 q ≤ 2*q
  point : Layer.PointBound V q
  prices : aux = extra V q

theorem market (h : capacity C3 ≤ 9/4) : Nonempty Market := by
  obtain ⟨V⟩ := global_exists cap
  obtain ⟨q,l,u,hq,hp⟩ := Layer.point_max V
  obtain ⟨t,ht⟩ := contacts V grid
  refine ⟨⟨V,t,ht,extra V q,?_⟩,q,l,u,hq,hp q le_rfl,rfl⟩
  intro i hi
  interval_cases i <;> rw [extra] <;> constructor <;>
    linarith [rate_lower V,rate_le V,tail_lower V,tail_upper V h,one_le_capacity C3_diag,
      (gate_bounds V (by linarith) u).1,(gate_bounds V (by linarith) u).2]

lemma Market.direct (M : Market) (b : Book) (i : ℕ) (hi : i < 5 := by decide) :
    M.Valid b (Price.direct (ref b) i) (extra M.V M.q i) := by
  rw [← M.prices]
  have u := M.toPanel.direct b i
  interval_cases i <;> exact u

lemma Market.inverse (M : Market) (b : Book) (i : ℕ) (hi : i < 5 := by decide) :
    M.Valid b (Price.inverse (ref b) i) (extra M.V M.q i)⁻¹ := by
  rw [← M.prices]
  have u := M.toPanel.inverse b i
  interval_cases i <;> exact u

lemma Market.gamma (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 3) (capacity C3) := M.direct b 3

lemma Market.gammaInv (M : Market) (b : Book) :
    M.Valid b (Price.inverse (ref b) 3) (capacity C3)⁻¹ := M.inverse b 3

lemma Market.pointCost (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 0) M.q := M.direct b 0

lemma Market.firstGate (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 4) (gateValue M.V M.q) := M.direct b 4

lemma Market.coeff (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 1) (rate M.V) := M.direct b 1

lemma Market.continuation (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 2) (tail M.V) := M.direct b 2

end
end Shannon.Axial
