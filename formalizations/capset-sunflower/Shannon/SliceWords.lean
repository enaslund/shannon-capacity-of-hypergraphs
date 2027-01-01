module

public import Shannon.Ternary
import Mathlib.Tactic.Eval
meta import Shannon.Ternary

@[expose] public section

/-!
# The projected eight-coordinate construction

The two low bits of each label specify the nonzero positions in the
ordered pair. The remaining digits of the label give the class.

* 0 is the center and 1, 2 are its translates.
* 3, 4 are the ordinary sites on the two sides.
* 5 is the common part of the zero slice and 6, 7 extend it in opposite directions.
* 8, 9 are the marked sites. Class 10 is the origin.

The words use six ternary coordinates. Pair completion checks a table of
possible nonconstant readings of classes. The table also covers overlaps.
-/

namespace Shannon.Axial.Slice
open Ternary

/-- Sorting each row lets `SliceProjected` prove distinctness by comparing neighbors. -/
def rows : List (ℕ × List Word) := eval%
  List.map (fun p : ℕ × List Word => (p.1, p.2.mergeSort fun x y => index x ≤ index y)) [
  (0, faces [34, 36, 40, 48]),
  (3, faces [32]),
  (4, faces [34, 36, 40, 48] 1),
  (7, faces [32] 1),
  (8, faces [34, 36, 40, 48] 0 1),
  (11, faces [32] 0 1),
  (12, faces [15, 23] 32 ++ faces [27, 29] 0 32),
  (13, faces [14, 22] 32 ++ faces [26, 28] 0 32),
  (14, faces [14, 22] 32 ++ faces [26, 28] 0 32),
  (15, faces [7, 13, 19] 0 32 ++ faces [11, 21, 25] 32),
  (16, faces [15, 23] 0 32 ++ faces [27, 29] 32),
  (17, faces [14, 22] 0 32 ++ faces [26, 28] 32),
  (18, faces [14, 22] 0 32 ++ faces [26, 28] 32),
  (19, faces [7, 13, 19] 32 ++ faces [11, 21, 25] 0 32),
  (21, faces [2, 4, 8, 16]),
  (22, faces [2, 4, 8, 16]),
  (24, faces [2, 4, 8, 16] 1),
  (27, [(1, 0)]),
  (28, faces [2, 4, 8, 16] 0 1),
  (31, [(0, 1)]),
  (32, faces [2, 4, 8, 16] ++ faces [14, 22] 32 ++ faces [26, 28] 0 32),
  (33, faces [3, 5] 32 ++ faces [9, 17] 0 32 ++ parity 1 1 (faces [63])),
  (34, faces [3, 5] 32 ++ faces [9, 17] 0 32 ++ parity 1 0 (faces [63])),
  (35, [(0, 0)] ++ faces [6, 10, 20] 0 32 ++ faces [12, 18, 24] 32),
  (36, faces [2, 4, 8, 16] ++ faces [14, 22] 0 32 ++ faces [26, 28] 32),
  (37, faces [3, 5] 0 32 ++ faces [9, 17] 32 ++ parity 1 1 (faces [63])),
  (38, faces [3, 5] 0 32 ++ faces [9, 17] 32 ++ parity 1 0 (faces [63])),
  (39, [(0, 0)] ++ faces [6, 10, 20] 32 ++ faces [12, 18, 24] 0 32),
  (40, [(0, 0)])]

def bit (n : ℕ) : Fin 2 := if n % 2 = 0 then 1 else 0

/-- Bit `11*j+k` of row `i` permits the triple `i,j,k`. -/
def crosses (i j k : ℕ) : Bool :=
  let table : List ℕ := [
  1623306131542298437389571343001344, 5554942727614495767719746532933764,
  2957526029230107476742048337889346, 21417194074906066482729976405180424,
  10708161031130982337465408242090000, 41740108958110611532413926553157632,
  166412305964406947891342049261129732, 83294971330934616595765230049429506,
  998214483028768461866216319315730689, 997742432003768645555160205807968769,
  487015524656035326132666893344769]
  (table.getD i 0).testBit (11 * j + k)

def skip (i j k : ℕ) :=
  (bit i).val + (bit j).val + (bit k).val == 2

def check (i j k : ℕ) : Bool :=
  skip i j k || skip (i / 2) (j / 2) (k / 2) || crosses (i / 4) (j / 4) (k / 4)

theorem form : rows.all (fun r => r.2.all valid) = true := by decide +kernel

theorem pad : ∀ r ∈ rows, ∀ x ∈ r.2, digit x 6 = 0 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem pairs : rows.all (fun u => rows.all (WordCheck.compareRows rows check u)) = true := by
  iterate 29
    refine WordCheck.checkHead (by decide +kernel) ?_
  rfl

theorem table {i j k : ℕ} (a : S2 (bit i) (bit j) (bit k))
    (b : S2 (bit (i / 2)) (bit (j / 2)) (bit (k / 2)))
    (h : check i j k) :
    crosses (i / 4) (j / 4) (k / 4) || crosses (j / 4) (i / 4) (k / 4) := by
  unfold S2 at a b
  simp [check, skip, a, b] at h
  simp [h]

end Shannon.Axial.Slice
