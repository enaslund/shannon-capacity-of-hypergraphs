module

public import Corners.Binary.Project
public import Corners.Binary.Recycle
public import Mathlib.Data.Fin.VecNotation

/-! # The sixteen occupied cells from Appendix B -/

@[expose] public section
namespace Corners.Binary
open Coding Finset

abbrev Cell := Fin 16

def C : Cell → ℕ := ![7,15,6,10,22,26,4,29,49,56,34,12,8,19,11,3]
def row : Cell → Fin 6 := ![0,0,1,1,2,2,2,3,3,3,3,4,4,5,5,5]
def col : Cell → Fin 5 := ![0,2,0,1,1,2,4,0,1,2,3,1,3,2,3,4]
def D : Cell → ℕ := ![1,2,2,3,4,4,1,3,4,4,3,2,1,3,2,2]

def rows : Fin 6 → ℕ := ![22,16,52,168,20,33]
def cols : Fin 5 → ℕ := ![42,93,116,53,7]

def bits (n : ℕ) : Fin 2 → ZMod 2 := ![n,↑(n/2 : ℕ)]
def score (a : Cell) : ℕ := 3^(4-D a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- If the triple differs, an arm has an earlier deletion round. -/
lemma cells : ∀ a b c : Cell, row a = row c → col a = col b →
    bits (row b) + bits (col b) = bits (row c) + bits (col c) →
    a = b ∧ a = c ∨ 2 * score a < score b + score c := by
  decide +kernel

lemma total : ∑ a, C a = 311 := by decide +kernel

lemma row_bound : (∑ i, rows i)^311 ≤ 4^311 * ∏ a, rows (row a)^C a := by decide +kernel
lemma col_bound : (∑ i, cols i)^311 ≤ 4^311 * ∏ a, cols (col a)^C a := by decide +kernel

lemma joint : 693^(2*311) * (∏ a, C a^C a) < (200^2*311)^311 := by decide +kernel

end Corners.Binary
