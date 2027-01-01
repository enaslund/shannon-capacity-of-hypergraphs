module

public import Shannon.ContactPrices
public import Shannon.AxialIteration
public import Shannon.TritSlope
public import Shannon.ParityLimit
public import Shannon.ShortRecurrence
public import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Eval
meta import Shannon.ContactPrices

@[expose] public section

/-!
# Evaluating products and ordered sums at supporting points

All rows use a single valuation, its point fraction, the first two
signed ranks, the continuation coefficients and the same contacts.
-/

namespace Shannon.Axial
open Tensor Target Tangent

/-- Frequencies in millionths, in the order used by the certificate. -/
def grid : ℕ → ℕ := Grid.read 20 (eval% Grid.pack 20
  [19345, 24016, 30406, 33221, 35412, 39747, 42735, 45230, 49978, 54241, 57431, 59521, 64385, 70217,
   73959, 76748, 79743, 84765, 89603, 95080, 99856, 104727, 109332, 112556, 114372, 116800, 120221,
   125064, 130017, 134536, 139855, 144412, 149633, 152952, 155320, 159655, 164750, 168507, 171676,
   175123, 180466, 186049, 188244, 190323, 194264, 198432, 200053, 204369, 210038, 212942, 216192,
   220660, 225351, 229966, 235130, 240877, 245669, 250678, 255930, 260266, 264549, 269691, 275157,
   279922, 285823, 290327, 294950, 299324, 304886, 310111, 313841, 320262, 324896, 331648, 336025,
   339390, 344758, 345825, 346975, 348627, 349969, 349975, 351468, 352978, 353369, 356123, 355495,
   356727, 357686, 359465, 360019, 361431, 362226, 363074, 363967, 365107, 365822, 366903, 368373,
   369375, 370482, 371046, 371707, 373041, 374069, 374537, 375670, 376850, 378420, 379259, 379865,
   380363, 381192, 382738, 383054, 385058, 387940, 386173, 386572, 388549, 389147, 390614, 391344,
   392477, 392507, 394741, 396513, 397906, 398438, 399444, 400880, 404213, 403777, 404354, 404282,
   405096, 405882, 407344, 407993, 409067, 410020, 411000, 411842, 413007, 414161, 415112, 416224,
   417096, 417979, 419194, 419855, 420928, 419064, 422859, 424358, 425514, 425852, 427314, 427649,
   429202, 429706, 431205, 432036, 433157, 434048, 435061, 436023, 436495, 436120, 436288, 436452,
   437757, 438217, 440809, 2133, 444972, 448726, 449772, 452789, 451972, 454487, 456000, 459628,
   472144, 479315, 480957, 484792, 482484, 485229, 484793, 483296, 496856, 492841, 490338, 499032,
   3999, 506808, 520495, 5587, 547006, 7440, 8489, 9696, 516258, 11804, 13089, 14798, 15199, 15650,
   16969, 18528, 555500, 559000, 560000, 559800, 562560, 566612, 572028, 582513, 565873, 565505,
   589118, 587112, 588805, 591898, 594263, 594658, 595193, 604256, 606380, 607333, 606387, 608049,
   608655, 609378, 611306, 611106, 611461, 611842, 612048, 612118, 614504, 614920, 616142, 617000,
   618474, 618486, 620000, 622005, 623000, 625157, 625500, 627500, 629235, 630000, 632838, 639999,
   642500, 645000, 650000, 657500, 660000, 668039, 670007, 692806, 692819, 699891, 719993, 737714,
   737713, 767128, 774603, 786861, 803134, 820000, 840358, 846844, 848065, 861655, 876912, 882220,
   890000, 894972, 900799, 912634, 907755, 920275, 921711, 927284, 928788, 934144, 940000, 943267,
   946241, 954955, 958066, 964685, 970327, 974893, 979879, 982747, 984289, 985991, 987488, 992769,
   994485, 996924, 997921, 999000, 127913, 138918, 139322, 161709, 208750, 256955, 270939, 277024,
   277517, 283347, 286935, 287851, 288799, 292586, 296818, 298114, 311814, 408319, 408702, 408842,
   412425, 418444, 430712, 927281, 928731])

def tritGrid : ℕ → ℕ := Grid.read 20 (eval% Grid.pack 20
  [8751, 16085, 32426, 39050, 46394, 58347, 64015, 70621, 73926, 81494, 84946, 89786, 94727, 99450,
   104985, 110333, 115609, 119394, 124579, 128995, 133262, 139367, 144030, 145990, 114600, 117078,
   117867, 117967, 119169, 119739, 185905, 190516, 194849, 200106, 204837, 210096, 215121, 220046,
   225015, 229999, 235005, 240015, 245014, 250024, 260070, 270090, 280068, 290061, 120167, 310045,
   320011, 329986, 339976, 349948, 359918, 369921, 380017, 389924, 400218, 410147, 420047, 436041,
   449784, 454457, 463260, 468949, 478799, 491651, 498956, 510522, 521871, 532200, 537328, 552063,
   560323, 121200, 580015, 588199, 600779, 610380, 624489, 629404, 642869, 654182, 661129, 673976,
   681794, 690363, 699021, 711698, 721449, 728780, 743770, 750932, 760435, 774855, 787670, 793413,
   801041, 813050, 819778, 827387, 840734, 850087, 860819, 870000, 882630, 888504, 903833, 910179,
   920335, 929976, 939373, 952939, 969428, 969787, 984640, 71700, 76293, 77675, 78313, 81494, 87435,
   87720, 88164, 88972, 91014, 92725, 97284, 97632, 122113, 123043, 114951, 124323, 125331, 126710,
   127469, 128636, 126859, 130473, 130924, 131438, 132235, 135315, 142914, 143000, 202592, 202912,
   204079, 204513, 205535, 205816, 206159, 206168, 206705, 424500, 425000, 426000, 38238, 72098,
   73342, 76127, 76939, 77310, 86632, 88520, 108207, 113015, 116637, 117300, 117900, 122158, 122200,
   122600, 127000, 127800, 129100, 131162, 132400, 133000, 134781, 137033, 141309, 143700, 185025,
   202257, 203850, 206717])

abbrev rest := Grid.rest grid
abbrev support := Grid.support grid

/-- The two contacts for the rank estimate at frequencies 0.82 and 0.94. -/
abbrev anchorSample : ℕ := 274
abbrev flatSample : ℕ := 291

def scored (b : Book) :=
  Price.fixed 283712000 282994397 * b.direct 4 +
    Price.fixed 69102147 37092641603584 * (N 1 + N 255 * b.direct 1)

/-- Reserve the first point slot for the secant slope. -/
def secantKey := 10
def shortKey (n : ℕ) := ((n + 1) * 6 + 4) + 6
def meanKey (n : ℕ) := (n * 6 + 5) + 6

noncomputable section
open Layer.Active

def extra (V : Global cap) (q : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => rate V
  | 2 => tail V
  | 3 => capacity C3
  | 4 => Wave.blend V q
  | 5 => Parity.width V
  | i + 6 => if i = 4 then secant V
      else if i % 6 = 4 then Short.point V (i / 6 - 1)
      else Wave.blend V (Short.effective V (i / 6))

structure Market extends Panel cap grid tritGrid where
  q : ℝ
  lo : 1 / 2 ≤ q
  hi : q ≤ 1
  bound : S V 1 q ≤ 2 * q
  point : Layer.PointBound V q
  hΓ : capacity C3 ≤ 9 / 4
  prices : aux = extra V q

theorem market (h : capacity C3 ≤ 9 / 4) : Nonempty Market := by
  obtain ⟨V⟩ := global_exists cap
  obtain ⟨t, ht⟩ := contacts V grid
  obtain ⟨tr, ht'⟩ := tritContacts V tritGrid
  obtain ⟨q, l, u, hq, hp⟩ := Layer.point_max V
  refine ⟨⟨V, t, ht, tr, ht', extra V q, ?_⟩, q, l, u, hq, hp q le_rfl, h, rfl⟩
  intro i
  rcases lt_or_ge i 6 with hi | hi
  · interval_cases i <;> rw [extra] <;> constructor <;>
      linarith [rate_lower V, rate_le V, tail_lower V, tail_upper V h, one_le_capacity C3_diag,
      (Wave.blend_bounds V (by linarith) u).1, (Wave.blend_bounds V (by linarith) u).2,
      (Parity.width_bounds V).1, (Parity.width_bounds V).2]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [extra]
    split_ifs
    · constructor <;> linarith [secant_bounds V, rate_lower V]
    · constructor <;> linarith [Short.lower V (i / 6 - 1), Short.upper V (i / 6 - 1)]
    · have e := Short.effective_bounds V (i / 6)
      constructor <;> linarith [Wave.blend_bounds V e.1 e.2]

lemma Market.secant_value (M : Market) : M.value secantKey = secant M.V := by
  rw [secantKey, show 10 = 4 + 6 by rfl, Panel.value, M.prices]
  rfl

lemma Market.short (M : Market) (n : ℕ) : M.value (shortKey n) = Short.point M.V n := by
  rw [shortKey, Panel.value, M.prices, extra,
    ite_eq_right (show (n + 1) * 6 + 4 ≠ 4 by omega),
    show ((n + 1) * 6 + 4) % 6 = 4 by omega,
    show ((n + 1) * 6 + 4) / 6 - 1 = n by omega]
  rfl

lemma Market.mean (M : Market) (n : ℕ) :
    M.value (meanKey n) = Wave.blend M.V (Short.effective M.V n) := by
  rw [meanKey, Panel.value, M.prices, extra, show (n * 6 + 5) % 6 = 5 by omega,
    show (n * 6 + 5) / 6 = n by omega, ite_eq_right (show n * 6 + 5 ≠ 4 by omega)]
  rfl

lemma Market.direct (M : Market) (b : Book) (i : ℕ) (hi : i < 6 := by decide) :
    M.Valid b (b.direct i) (extra M.V M.q i) := by
  rw [← M.prices, ← M.value_aux hi]
  exact M.toPanel.direct b i

lemma Market.inverse (M : Market) (b : Book) (i : ℕ) (hi : i < 6 := by decide) :
    M.Valid b (b.inverse i) (extra M.V M.q i)⁻¹ := by
  rw [← M.prices, ← M.value_aux hi]
  exact M.toPanel.inverse b i

lemma Market.gamma (M : Market) (b : Book) :
    M.Valid b (b.direct 3) (capacity C3) := M.direct b 3

lemma Market.gammaInv (M : Market) (b : Book) :
    M.Valid b (b.inverse 3) (capacity C3)⁻¹ := M.inverse b 3

lemma Market.pointCost (M : Market) (b : Book) :
    M.Valid b (b.direct 0) M.q := M.direct b 0

lemma Market.rankBlend (M : Market) (b : Book) :
    M.Valid b (b.direct 4) (Wave.blend M.V M.q) := M.direct b 4

lemma Market.coeff (M : Market) (b : Book) :
    M.Valid b (b.direct 1) (rate M.V) := M.direct b 1

lemma Market.rankScore (M : Market) (b : Book) :
    M.Valid b (scored b) (Wave.score M.V M.q) := by
  have e := ((M.rational b 283712000 282994397).mul
    (M.rankBlend b)).add ((M.rational b 69102147 37092641603584).mul
      ((M.one b).add ((M.literal b 255).mul (M.coeff b))))
  norm_num only [Nat.cast_ofNat] at e
  exact e.mono (Wave.blend_le M.V (by linarith [M.lo]) M.hi).2

lemma Market.continuation (M : Market) (b : Book) :
    M.Valid b (b.direct 2) (tail M.V) := M.direct b 2

lemma Market.width (M : Market) (b : Book) :
    M.Valid b (b.direct 5) (Parity.width M.V) := M.direct b 5

lemma Market.anchor (M : Market) : (M.t anchorSample).p = 0.82 := by
  rw [M.chosen, Grid.freq, show Grid.tick grid anchorSample = 820000 by decide]
  norm_num

lemma Market.flat (M : Market) : (M.t flatSample).p = 0.94 := by
  rw [M.chosen, Grid.freq, show Grid.tick grid flatSample = 940000 by decide]
  norm_num

end
end Shannon.Axial
