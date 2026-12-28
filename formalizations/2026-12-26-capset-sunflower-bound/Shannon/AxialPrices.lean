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

/-- Frequencies in millionths, in the order used by the certificate. -/
def samples : List ℕ :=
  [20000, 24000, 30000, 32000, 35000, 40000, 44000, 45000, 50000, 55000, 58000, 60000, 65000,
   70000, 77000, 80000, 90000, 95000, 100000, 110000, 113000, 117000, 120000, 125000, 130000,
   135000, 140000, 145000, 150000, 153000, 160000, 170000, 172000, 180000, 188000, 190000,
   195000, 200000, 201000, 213000, 220000, 240000, 245000, 260000, 270000, 290000, 295000,
   320000, 340000, 345000, 347000, 348000, 349000, 350000, 351000, 352000, 353000, 354000,
   355000, 356000, 357000, 358000, 359000, 360000, 361000, 362000, 363000, 364000, 365000,
   366000, 367000, 370000, 375000, 380000, 385000, 390000, 395000, 400000, 405000, 410000,
   415000, 420000, 425000, 430000, 435000, 436000, 437000, 438000, 439000, 440000, 441000,
   442000, 443000, 444000, 445000, 446000, 447000, 448000, 449000, 450000, 451000, 460000,
   470000, 495000, 500000, 520000, 540000, 545000, 560000, 570000, 580000, 590000, 595000,
   597500, 600000, 605000, 607000, 609000, 610000, 611000, 612000, 612500, 613000, 614000,
   615000, 616000, 617000, 618000, 620000, 623000, 625000, 627500, 630000, 635000, 640000,
   642500, 645000, 650000, 657500, 660000, 665000, 670000, 680000, 695000, 700000, 720000,
   745000, 750000, 770000, 780000, 795000, 800000, 820000, 840000, 845000, 850000, 860000,
   870000, 880000, 890000, 895000, 900000, 905000, 910000, 915000, 920000, 925000, 930000,
   935000, 940000, 945000, 950000, 955000, 960000, 965000, 970000, 975000, 980000, 983000,
   985000, 987000, 990000, 993000, 995000, 997000, 998000, 999000]

abbrev grid := samples.map (· * 1000)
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
