module

public import Shannon.ContactPrices
public import Shannon.AxialIteration
public import Shannon.TritSlope
public import Shannon.ParityCost
public import Shannon.PointContact
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Evaluating products and ordered sums at supporting points

All rows use a single valuation, its point fraction, the first two
signed ranks, the continuation coefficients and the same contacts.
-/

namespace Shannon.Axial
open Tensor Target Tangent

/-- Frequencies in millionths, in the order used by the certificate. -/
def samples : List ℕ :=
  [20000, 24000, 30000, 32000, 35000, 40000, 44000, 45000, 50000, 55000, 58000, 60000, 65000,
   70000, 75000, 77000, 80000, 85000, 90000, 95000, 100000, 105000, 110000, 113000, 115000,
   117000, 120000, 125000, 130000, 135000, 140000, 145000, 150000, 153000, 155000, 160000,
   165000, 170000, 172000, 175000, 180000, 185000, 188000, 190000, 195000, 200000, 201000,
   205000, 210000, 213000, 215000, 220000, 225000, 230000, 235000, 240000, 245000, 250000,
   255000, 260000, 265000, 270000, 275000, 280000, 285000, 290000, 295000, 300000, 305000,
   310000, 315000, 320000, 325000, 330000, 335000, 340000, 345000, 347000, 348000, 349000,
   350000, 351000, 352000, 353000, 354000, 355000, 356000, 357000, 358000, 359000, 360000,
   361000, 362000, 363000, 364000, 365000, 366000, 367000, 368000, 369000, 370000, 371000,
   372000, 373000, 374000, 375000, 376000, 377000, 378000, 379000, 380000, 381000, 382000,
   383000, 384000, 385000, 386000, 387000, 388000, 389000, 390000, 391000, 392000, 393000,
   394000, 395000, 396000, 397000, 398000, 399000, 400000, 401000, 402000, 403000, 404000,
   405000, 406000, 407000, 408000, 409000, 410000, 411000, 412000, 413000, 414000, 415000,
   416000, 417000, 418000, 419000, 420000, 421000, 422000, 423000, 424000, 425000, 426000,
   427000, 428000, 429000, 430000, 431000, 432000, 433000, 434000, 435000, 436000, 437000,
   438000, 439000, 440000, 441000, 442000, 443000, 444000, 445000, 446000, 447000, 448000,
   449000, 450000, 451000, 460000, 470000, 475000, 478500, 482000, 485500, 489000, 492500,
   495000, 496000, 499500, 500000, 503000, 506500, 510000, 513500, 517000, 520000, 520500,
   524000, 527500, 531000, 534500, 538000, 540000, 541500, 545000, 548500, 552000, 555500,
   559000, 560000, 562500, 566000, 569500, 570000, 573000, 576500, 580000, 583500, 587000,
   590000, 590500, 594000, 595000, 597500, 600000, 601000, 604500, 605000, 607000, 608000,
   609000, 610000, 611000, 611500, 612000, 612500, 613000, 614000, 615000, 616000, 617000,
   618000, 618500, 620000, 622000, 623000, 625000, 625500, 627500, 629000, 630000, 635000,
   640000, 642500, 645000, 650000, 657500, 660000, 665000, 670000, 680000, 695000, 700000,
   720000, 745000, 750000, 770000, 780000, 795000, 800000, 820000, 840000, 845000, 850000,
   860000, 870000, 880000, 890000, 895000, 900000, 905000, 910000, 915000, 920000, 925000,
   930000, 935000, 940000, 945000, 950000, 955000, 960000, 965000, 970000, 975000, 980000,
   983000, 985000, 987000, 990000, 993000, 995000, 997000, 998000, 999000, 128200, 138600,
   139200, 162400, 208800, 256900, 271900, 276900, 277900, 282900, 287500, 287900, 288300,
   292900, 296700, 298200, 311900, 408400, 408700, 408800, 412400, 418600, 430400, 928100,
   928700]

def tritSamples : List ℕ :=
  [10000, 20000, 30000, 40000, 50000, 60000, 65000, 70000, 75000, 80000, 85000, 90000, 95000,
   100000, 105000, 110000, 115000, 120000, 125000, 130000, 135000, 140000, 145000, 150000,
   155000, 160000, 165000, 170000, 175000, 180000, 185000, 190000, 195000, 200000, 205000,
   210000, 215000, 220000, 225000, 230000, 235000, 240000, 245000, 250000, 260000, 270000,
   280000, 290000, 300000, 310000, 320000, 330000, 340000, 350000, 360000, 370000, 380000,
   390000, 400000, 410000, 420000, 430000, 440000, 450000, 460000, 470000, 480000, 490000,
   500000, 510000, 520000, 530000, 540000, 550000, 560000, 570000, 580000, 590000, 600000,
   610000, 620000, 630000, 640000, 650000, 660000, 670000, 680000, 690000, 700000, 710000,
   720000, 730000, 740000, 750000, 760000, 770000, 780000, 790000, 800000, 810000, 820000,
   830000, 840000, 850000, 860000, 870000, 880000, 890000, 900000, 910000, 920000, 930000,
   940000, 950000, 960000, 970000, 980000, 71600, 76200, 77800, 79000, 81000, 87500, 87700,
   88100, 89000, 91000, 92000, 97400, 97600, 112500, 114300, 114700, 117800, 118300, 119600,
   123000, 123100, 126300, 128200, 128300, 133300, 137200, 139000, 142200, 143000, 202800,
   203100, 204000, 204500, 205500, 206000, 206200, 206300, 207000, 424500, 425000, 426000,
   37600, 72700, 73300, 76000, 76900, 77300, 87300, 88500, 108600, 112100, 116000, 117300,
   117900, 121500, 122200, 122600, 127000, 127800, 129100, 131200, 132400, 133000, 133500,
   137000, 142100, 143700, 183800, 202600, 203700, 206700]

abbrev grid := samples.map (· * 1000)
abbrev tritGrid := tritSamples.map (· * 1000)
abbrev tick := Grid.tick grid
abbrev share := Grid.share grid
abbrev rest := Grid.rest grid
abbrev support := Grid.support grid

def pointIndex (i : ℕ) : ℕ := if i ≤ 199 ∧ tick i ≤ tick 199 then i else 199

def scored (b : Book) :=
  Price.fixed 16065621000 16024939763 * Price.direct (ref b) 4 +
    Price.fixed 3975724013 2100420904615936 * (N 1 + N 255 * Price.direct (ref b) 1)

noncomputable section

def extra (V : Global cap) (q : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => rate V
  | 2 => tail V
  | 3 => capacity C3
  | 4 => Wave.blend V q
  | _+5 => Parity.width V

structure Market extends Panel cap grid tritGrid where
  q : ℝ
  pointLine : PointLine V q (t 199).right
  bound : ∀ i, (t (pointIndex i)).left + (t (pointIndex i)).right * q ≤ 2*q
  point : Layer.PointBound V q
  hΓ : capacity C3 ≤ 9/4
  prices : aux = extra V q

lemma Market.lo (M : Market) : 1/4 ≤ M.q := M.pointLine.lo
lemma Market.hi (M : Market) : M.q ≤ 1 := M.pointLine.hi.trans (by norm_num)

theorem market (h : capacity C3 ≤ 9/4) : Nonempty Market := by
  obtain ⟨V⟩ := global_exists cap
  obtain ⟨t,ht⟩ := contacts V grid
  obtain ⟨tr,ht'⟩ := tritContacts V tritGrid
  obtain ⟨q,line,hp,hq⟩ := point_line V h t 199 (by
    rw [ht,Grid.freq,show Grid.tick grid 199 = 520000000 by decide]
    norm_num)
  have l := line.lo
  have u : q ≤ 1 := line.hi.trans (by norm_num)
  have f (i : ℕ) : (t (pointIndex i)).left + (t (pointIndex i)).right * q ≤ 2*q := by
    unfold pointIndex
    split
    · rename_i p
      exact hq _ p.1 (by rw [ht,ht,Grid.freq,Grid.freq]; gcongr; exact p.2)
    · exact hq _ le_rfl le_rfl
  refine ⟨⟨V,t,ht,tr,ht',extra V q,?_⟩,q,line,f,hp,h,rfl⟩
  intro i hi
  interval_cases i <;> rw [extra] <;> constructor <;>
    linarith [rate_lower V,rate_le V,tail_lower V,tail_upper V h,one_le_capacity C3_diag,
      (Wave.blend_bounds V (by linarith) u).1,(Wave.blend_bounds V (by linarith) u).2,
      (Parity.width_bounds V).1,(Parity.width_bounds V).2]

lemma Market.direct (M : Market) (b : Book) (i : ℕ) (hi : i < 6 := by decide) :
    M.Valid b (Price.direct (ref b) i) (extra M.V M.q i) := by
  rw [← M.prices]
  have u := M.toPanel.direct b i
  interval_cases i <;> exact u

lemma Market.inverse (M : Market) (b : Book) (i : ℕ) (hi : i < 6 := by decide) :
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

lemma Market.rankBlend (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 4) (Wave.blend M.V M.q) := M.direct b 4

lemma Market.coeff (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 1) (rate M.V) := M.direct b 1

lemma Market.rankScore (M : Market) (b : Book) :
    M.Valid b (scored b) (Wave.score M.V M.q) := by
  have e := ((M.fixed b (by decide : 0 < 16065621000) (by decide : 0 < 16024939763)).mul
    (M.rankBlend b)).add ((M.fixed b (by decide : 0 < 3975724013) (by decide : 0 < 2100420904615936)).mul
      ((M.num b (by decide : 0 < 1)).add ((M.num b (by decide : 0 < 255)).mul (M.coeff b))))
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at e
  exact e.mono (Wave.blend_le M.V (by linarith [M.lo]) M.hi).2

lemma Market.continuation (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 2) (tail M.V) := M.direct b 2

lemma Market.width (M : Market) (b : Book) :
    M.Valid b (Price.direct (ref b) 5) (Parity.width M.V) := M.direct b 5

lemma Market.anchor (M : Market) : (M.t 274).p = 0.82 := by
  rw [M.chosen, Grid.freq, show Grid.tick grid 274 = 820000000 by decide]
  norm_num

lemma Market.flat (M : Market) : (M.t 291).p = 0.94 := by
  rw [M.chosen, Grid.freq, show Grid.tick grid 291 = 940000000 by decide]
  norm_num

end
end Shannon.Axial
