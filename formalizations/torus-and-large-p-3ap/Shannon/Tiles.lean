module

public import Shannon.Values
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Two polynomial bounds for a stopping rule on intervals

False is the endpoint role and true is the middle role. Each row records
the integral from zero at its left endpoint, in units of 1/(60·10⁸),
then the coefficients in increasing degree, in units of 1/10⁸.
-/

namespace Shannon.Tests

noncomputable section

structure Tile where
  j : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def Tile.f (p : Tile) (x : ℝ) :=
  (p.a + x * (p.b + x * (p.c + x * (p.d + x * p.e)))) / 100000000

def Tile.prim (p : Tile) (x : ℝ) :=
  (p.j + x * (60*p.a + x * (30*p.b + x * (20*p.c + x * (15*p.d + x * (12*p.e)))))) /
    6000000000

def count : Bool → ℕ
  | false => 10
  | true => 5

def left : Bool → ℝ
  | false => 0
  | true => 1

def right : Bool → ℝ
  | false => 1
  | true => 0

def tile : Bool → ℕ → Tile
  | false, 0 => ⟨0, 19121573, 60880846, -29745745, 11937317, -2448214⟩
  | false, 1 => ⟨2528486047, 59745877, 27408450, -8497094, 1764805, -309424⟩
  | false, 2 => ⟨6788309274, 80112714, 14470983, -4970250, 659943, -77219⟩
  | false, 3 => ⟨11938769121, 90196270, 6201436, -2715785, 859135, -151762⟩
  | false, 4 => ⟨17493338582, 94389395, 2740224, -1012089, 299204, -47121⟩
  | false, 5 => ⟨23222589830, 96369714, 1425177, -388115, 118061, -20374⟩
  | false, 6 => ⟨29041292107, 97504563, 921634, -152210, 38167, -6390⟩
  | false, 7 => ⟨34916666532, 98305863, 706155, -74614, 13763, -2087⟩
  | false, 8 => ⟨40834892083, 98949180, 589867, -45389, 5771, -713⟩
  | false, 9 => ⟨46788709122, 99498816, 513551, -32211, 3033, -289⟩
  | false, _ => ⟨0, 100000000, 0, 0, 0, 0⟩
  | true, 0 => ⟨0, 90775946, -29563047, -3671356, 2840481, -557817⟩
  | true, 1 => ⟨4522151641, 59824306, -30615584, 2418160, 1154921, -226685⟩
  | true, 2 => ⟨7256109276, 32555219, -23221239, 4577289, 317870, -85763⟩
  | true, 3 => ⟨8608069920, 14143476, -13456102, 4388615, -664906, 30439⟩
  | true, 4 => ⟨9131159398, 4441623, -6551834, 2579475, -537779, 50916⟩
  | true, _ => ⟨0, 0, 0, 0, 0, 0⟩

def drift (s : ℝ) := (1/2 + 11/5 * s) / 1000000000

def q (b : Bool) (i j : ℕ) (z : ℝ) :=
  if j ≤ i then (tile b (i-j)).prim z else (i + z - j) * left b

def hit (b : Bool) (i : ℕ) (z : ℝ) :=
  (q b i 0 z - q b i 3 z + left b * (q b i 1 z - q b i 3 z)) / 2

set_option maxHeartbeats 1600000 in
lemma step (b : Bool) (i : ℕ) (hi : i < count b) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1.591 + left b) * (tile b i).f z ≤ hit b i z +
      1000000000 * ((tile b i).f (z + drift (i + z)) - (tile b i).f z) := by
  have h := sub_nonneg.mpr hz'
  have h0 := pow_nonneg h 5
  have h1 := mul_nonneg hz (pow_nonneg h 4)
  have h2 := mul_nonneg (pow_nonneg hz 2) (pow_nonneg h 3)
  have h3 := mul_nonneg (pow_nonneg hz 3) (pow_nonneg h 2)
  have h4 := mul_nonneg (pow_nonneg hz 4) h
  have h5 := pow_nonneg hz 5
  cases b <;> simp [count] at hi <;> interval_cases i <;>
    norm_num [left, tile, Tile.f, hit, q, Tile.prim, drift] <;>
    linarith only [h0,h1,h2,h3,h4,h5]


set_option maxHeartbeats 900000 in
lemma cross (b : Bool) (i : ℕ) (hi : i < count b) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1/10000000) :
    (tile b i).f (1 + z) ≤ (tile b (i+1)).f z := by
  have h := sub_nonneg.mpr hz'
  have h0 := pow_nonneg h 4
  have h1 := mul_nonneg hz (pow_nonneg h 3)
  have h2 := mul_nonneg (pow_nonneg hz 2) (pow_nonneg h 2)
  have h3 := mul_nonneg (pow_nonneg hz 3) h
  have h4 := pow_nonneg hz 4
  cases b <;> simp [count] at hi <;> interval_cases i <;>
    norm_num [tile, Tile.f] <;> linarith only [h0,h1,h2,h3,h4]

lemma join (b : Bool) (i : ℕ) (hi : i + 1 < count b) :
    (tile b i).prim 1 = (tile b (i+1)).prim 0 := by
  have : i < count b - 1 := by omega
  clear hi
  cases b <;> norm_num [count] at this <;> interval_cases i <;> norm_num [tile, Tile.prim]

lemma total :
    2.091 * 3 < (tile false 6).prim 0 + (tile true 3).prim 0 := by
  norm_num [tile, Tile.prim]

end
end Shannon.Tests

