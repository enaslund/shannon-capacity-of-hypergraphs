module

public import Shannon.Ternary
import Mathlib.Tactic.Eval
meta import Shannon.Ternary

@[expose] public section

/-!
# Six trits and one ordered position

The last digit of a label records the ordered position in its low bit.
Odd labels carry the doubled letter. The words themselves use the low six
bits of each mask. This makes ternary pair completion applicable unchanged.

The five pairs of center leaves encode the unshifted center and its four
translates. A four-digit label gives the direction in the thousands
place and the choice of ordinary or marked block in the hundreds.
Tens group the sites by terminal. The extended first arm uses labels
12xx, with an additional ternary split in each heavy color.
-/

namespace Shannon.Axial.Words
open Ternary

def bit (i : ℕ) : Fin 2 := if i % 2 = 1 then 0 else 1

def twoCenters (i j k : ℕ) : Bool :=
  let d := i / 2 + j / 2
  (i ≥ 2 && j ≥ 2) || d == 0 ||
    (if d ≥ 3 then k == 1215 else
      ((k % 1000 == 14 && k / 1000 != d) || (k % 1000 == 24 && k / 1000 == d)))

def mixed (i j k : ℕ) : Bool := i ≥ 2 || j / 1000 == k / 1000

def color (i : ℕ) := i % 10 / 2

def outer (i : ℕ) := if i / 10 = 121 then color i else i / 10 - 122

def rainbow (i j k : ℕ) : Bool := i != j && j != k && k != i

def marked (i : ℕ) : ℕ := if i / 100 % 10 = 0 then 0 else 1

def test (i j k : ℕ) : Bool :=
  if i < 10 && j < 10 && k < 10 then i / 2 != j / 2 || j / 2 != k / 2
  else if i < 10 && j < 10 then twoCenters i j k
  else if j < 10 && k < 10 then twoCenters j k i
  else if k < 10 && i < 10 then twoCenters k i j
  else if i < 10 then mixed i j k
  else if j < 10 then mixed j k i
  else if k < 10 then mixed k i j
  else if i / 1000 != j / 1000 || j / 1000 != k / 1000 then true
  else if i / 100 != j / 100 || j / 100 != k / 100 then marked i + marked j + marked k != 2
  else if i / 10 == j / 10 && j / 10 == k / 10 then rainbow (color i) (color j) (color k)
  else i / 100 == 12 && i / 10 != 120 && j / 10 != 120 && k / 10 != 120 &&
    rainbow (outer i) (outer j) (outer k)

/-- In the first translated pair, labels 5, 2014 and 1024 form the
translated center. No proper triple reads two of these labels and a
site of the first arm with its extra ordinary tips. -/
def moved (i : ℕ) : Bool := i == 5 || i == 2014 || i == 1024

def conflict (i j k : ℕ) : Bool :=
  moved i && moved j && (moved k || (1000 ≤ k && k ≤ 1114))

def crossing (i j k : ℕ) : Bool :=
  test i j k && !(conflict i j k || conflict j k i || conflict k i j)

lemma proper (i : ℕ) : crossing i i i = false := by
  by_cases hi : i < 10 <;> simp [crossing, test, hi, rainbow]

/-- Only triples that can be read at the binary position need a test. -/
def testBit (p : ℕ → ℕ → ℕ → Bool) (i j k : ℕ) :=
  (bit i).val + (bit j).val + (bit k).val == 2 || p i j k

def leaves : List (ℕ × List Word) := eval% [
  (0, faces [4, 8, 16, 32]),
  (1, faces [2]),
  (2, faces [4, 8, 16, 32] 1),
  (3, faces [2] 1),
  (4, faces [4, 8, 16, 32] 0 1),
  (5, faces [2] 0 1),
  (6, faces [4, 8, 16, 32] 2),
  (7, [(0, 0), (0, 2)]),
  (8, faces [4, 8, 16, 32] 0 2),
  (9, [(0, 0), (2, 0)]),
  (1000, faces [30, 46]),
  (1001, faces [28, 44]),
  (1010, faces [20, 36] 9),
  (1011, faces [18] 5 ++ faces [34] 9 ++ parity 2 0 (faces [50] 1)),
  (1012, faces [20, 36] 1 8),
  (1013, faces [18] 1 4 ++ faces [34] 1 8 ++ parity 2 1 (faces [50] 1)),
  (1014, faces [16, 32] 1),
  (1020, faces [20, 36] 8 1),
  (1021, faces [18] 4 1 ++ faces [34] 8 1 ++ parity 2 0 (faces [50] 0 1)),
  (1022, faces [20, 36] 0 9),
  (1023, faces [18] 0 5 ++ faces [34] 0 9 ++ parity 2 1 (faces [50] 0 1)),
  (1024, faces [16, 32] 0 1),
  (1100, faces [11] ++ parity 2 1 (faces [63])),
  (1101, faces [9] ++ parity 2 0 (faces [61])),
  (1110, faces [5] 2 ++ faces [20, 36] 8),
  (1111, faces [4] 1 ++ faces [18] 8 ++ parity 2 0 (faces [38, 50])),
  (1112, faces [5] 0 2 ++ faces [20, 36] 0 8),
  (1113, faces [4] 0 1 ++ faces [18] 0 8 ++ parity 2 1 (faces [38, 50])),
  (1114, faces [4, 16, 32]),
  (1200, parity 2 1 (faces [63])),
  (1201, parity 2 0 (faces [61])),
  (1210, faces [6] 1 ++ faces [3, 20] 8),
  (1211, faces [4] 1 ++ faces [1, 18] 8),
  (1212, faces [6] 0 1 ++ faces [3, 20] 0 8),
  (1213, faces [4] 0 1 ++ faces [1, 18] 0 8),
  (1214, faces [4, 16]),
  (1215, faces [2]),
  (1220, faces [4] 40),
  (1221, faces [2] 36 ++ faces [2] 48),
  (1222, faces [4] 32 8),
  (1223, faces [2] 32 4 ++ faces [2] 32 16),
  (1224, [(32, 0)]),
  (1230, faces [4] 8 32),
  (1231, faces [2] 4 32 ++ faces [2] 16 32),
  (1232, faces [4] 0 40),
  (1233, faces [2] 0 36 ++ faces [2] 0 48),
  (1234, [(0, 32)]),
  (2000, faces [54, 58]),
  (2001, faces [52, 56]),
  (2010, faces [20, 24] 32 1),
  (2011, parity 2 0 (faces [14] 0 1) ++ faces [10] 16 1 ++ faces [6] 32 1),
  (2012, faces [20, 24] 0 33),
  (2013, parity 2 1 (faces [14] 0 1) ++ faces [10] 0 17 ++ faces [6] 0 33),
  (2014, faces [4, 8] 0 1),
  (2020, faces [20, 24] 33),
  (2021, parity 2 0 (faces [14] 1) ++ faces [10] 17 ++ faces [6] 33),
  (2022, faces [20, 24] 1 32),
  (2023, parity 2 1 (faces [14] 1) ++ faces [10] 1 16 ++ faces [6] 1 32),
  (2024, faces [4, 8] 1),
  (2100, faces [19, 35, 52] ++ parity 2 1 (faces [63])),
  (2101, faces [17, 22, 33] ++ parity 2 0 (faces [61])),
  (2110, faces [24] 32),
  (2111, faces [10] 4 ++ faces [10] 32),
  (2112, faces [24] 0 32),
  (2113, faces [10] 0 4 ++ faces [10] 0 32),
  (2114, faces [8])]

theorem sizes : leaves.map (fun r => (r.1, r.2.length)) =
    [(0, 8), (1, 2), (2, 8), (3, 2), (4, 8), (5, 2), (6, 8),
     (7, 2), (8, 8), (9, 2), (1000, 32), (1001, 16), (1010, 8), (1011, 12),
     (1012, 8), (1013, 12), (1014, 4), (1020, 8), (1021, 12), (1022, 8), (1023, 12),
     (1024, 4), (1100, 40), (1101, 20), (1110, 12), (1111, 14), (1112, 12), (1113, 14),
     (1114, 6), (1200, 32), (1201, 16), (1210, 12), (1211, 8), (1212, 12), (1213, 8),
     (1214, 4), (1215, 2), (1220, 2), (1221, 4), (1222, 2), (1223, 4), (1224, 1),
     (1230, 2), (1231, 4), (1232, 2), (1233, 4), (1234, 1), (2000, 32), (2001, 16),
     (2010, 8), (2011, 12), (2012, 8), (2013, 12), (2014, 4), (2020, 8), (2021, 12),
     (2022, 8), (2023, 12), (2024, 4), (2100, 56), (2101, 32), (2110, 4), (2111, 8),
     (2112, 4), (2113, 8), (2114, 2)] := by decide +kernel

theorem wellformed : leaves.all (fun r => r.2.all valid) = true := by decide +kernel

theorem last_zero : ∀ r ∈ leaves, ∀ x ∈ r.2, digit x 6 = 0 := by decide +kernel

theorem distinct : ∀ r ∈ leaves, r.2.Nodup := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem all_pairs : leaves.all (fun u =>
    leaves.all (WordCheck.compareRows leaves (testBit crossing) u)) = true := by
  iterate 66
    refine WordCheck.checkHead (by decide +kernel) ?_
  rfl

end Shannon.Axial.Words
