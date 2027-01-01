module

public import Shannon.ProjectiveAverage
import Mathlib.Tactic.Eval
public meta import Shannon.History

@[expose] public section

/-!
# A finite selection in seven binary coordinates

Map two generators of a lower plane and one extension to x, y, z.
Accept the flag if bit z in `row x y` is set. A row depends only on
the span of x and y. Its selected vectors form a union of cosets and
contain no triple with sum zero.

For fixed x draw an arrow y → z for each selected bit z in row y.
Two unions of rows then give all vertices reachable from y in
three steps. We check that y is absent. This rules out directed
triangles. Translating a whole row at once lets us check the coset
and zero-sum conditions without a search over pairs of extensions.

The table records the first three layers of `blocks7.xz` in the
2026-12-27 cap-rank construction. The last three lemmas verify the
selection and count it over all ordered triples of vectors.
-/

namespace Shannon.Layer.Active.Selection.Seven

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && every f n

def count (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + count f n

def slice (word i width : ℕ) := (word >>> (width * i)) % (1 <<< width)

/-! ## Reading the selection

Sort x, y, x + y. Only the two smallest vectors are needed to name
their span, even if it has dimension zero or one. At each span, one
bit per coset specifies the accepted extensions. Order the cosets
by their least element, including the zero coset.

There are 2,795 spans but just 260 different bit patterns. For each
span in lexicographic order, read one base-64 digit. A digit of
60 through 63 introduces a second digit. Together, these give
the quotient and remainder of the index minus 60 modulo 64.

All decoding happens at elaboration. The kernel checks the symmetries,
zero-sum tests and counts on the expanded table. -/

namespace Data

meta def patterns : Array ℕ :=
  #[0x66666666, 0xcccccccc, 0xaaaaaaaa, 0xf0f0f0f0, 0x3c3c3c3c, 0x5a5a5a5a, 0x96969696, 0x40010114,
    0x4010150, 0x33cc33cc33cc33cc, 0xf0ff0f00f0ff0f0, 0x410510, 0x54110, 0x10101010, 0x10010144,
    0x411104, 0x114104, 0x110540, 0x51140, 0x4128148241281482, 0x4224244242242442, 0x11003020,
    0x11001202, 0x40011500, 0x10014500, 0x4015100, 0x2010102, 0x30300, 0x20010120, 0x212100,
    0x1100110, 0x8980800, 0x80988000, 0x10103200, 0x10101022, 0x3002220, 0x3001210, 0x21003010,
    0x21002202, 0x8080808, 0x80808080, 0x88180008, 0x88900080, 0x1040104, 0x1400140, 0x5000500,
    0x41004100, 0x4040404, 0x40404040, 0x300c0000300c00, 0x4010080240100802, 0x3cc3c33c3cc3c33c,
    0x11110000, 0x19081000, 0x19100800, 0x91108000, 0x89088000, 0x89800800, 0x32101000, 0x10321000,
    0x1020102, 0x10981000, 0x9090000, 0x1200120, 0x81810000, 0x23200200, 0x13100200, 0x31201000,
    0x13021000, 0x31102000, 0x23022000, 0x1022022, 0x1021012, 0x21220002, 0x11120002, 0x1102030,
    0x1100212, 0x21300010, 0x3120010, 0x1201030, 0x1200222, 0x11300020, 0x3220020, 0x40150100,
    0x10450100, 0x4510100, 0x54010100, 0x9880080, 0x81880008, 0x1010202, 0x5050000, 0x90180010,
    0x90880080, 0x1012020, 0x41410000, 0x18880008, 0x18900010, 0x2442244224422442,
    0xf0f0f0f0f0f0f0f0, 0x55aa55aa55aa55aa, 0x1011010, 0x2023200, 0x2020230, 0x91801000,
    0x20203200, 0x20202012, 0x1000808, 0x1008080, 0x3000300, 0x21002100, 0x98101000, 0x98808000,
    0x98080800, 0xff00ff00ff00ff00, 0x302220, 0x223020, 0x221202, 0x1800888, 0x1088088, 0x81008808,
    0x9008880, 0x50500, 0x414100, 0x4010104, 0x40010140, 0x1010404, 0x11900080, 0x81900010,
    0x1014040, 0x9180010, 0x11180008, 0x10081090, 0x80088090, 0x189010, 0x889080, 0x8100888,
    0x80108088, 0x188808, 0x908880, 0x8800818, 0x10801018, 0x881808, 0x901810, 0x18009010,
    0x88009080, 0x8101090, 0x8808090, 0x18008808, 0x90008880, 0x10080888, 0x10808088, 0x88001808,
    0x90001810, 0x80080818, 0x80101018, 0x3c3c3c3c3c3c3c3c, 0xff00ff00ff00ff0, 0xc33cc33cc33cc33c,
    0xcccccccccccccccc, 0x1482148214821482, 0x504440, 0x11005040, 0x10010110, 0x11001404, 0x111100,
    0x10105400, 0x10101044, 0x54101000, 0x10541000, 0x11001100, 0x15041000, 0x101100, 0x111000,
    0x69699696, 0x32020200, 0x2320200, 0x1080108, 0x32202000, 0x20322000, 0x1800180, 0x1010800,
    0x1018000, 0x2021022, 0x2022012, 0x1010008, 0x10100230, 0x10102012, 0x20200230, 0x20201022,
    0x1010080, 0x90900, 0x818100, 0x8010108, 0x80010180, 0x80801088, 0x10108018, 0x80808018,
    0x10101088, 0x9080000, 0x80800890, 0x8088018, 0x8080890, 0x10100890, 0x8081088, 0x81800000,
    0x3030000, 0x21210000, 0x80809800, 0x10109800, 0x8089800, 0xff00ff00ff00ff00ff00ff00ff00ff00,
    0x420042004200420, 0x1842184218421842, 0x1002100210021002, 0x2882288228822882,
    0x802080208020802, 0xc000c000c000c00, 0x445040, 0x441404, 0x15100400, 0x51104000, 0x4540400,
    0x40544000, 0x44140004, 0x44500040, 0x5440040, 0x41440004, 0x45044000, 0x45400400, 0x1400444,
    0x1044044, 0x41004404, 0x5004440, 0xaa5555aa, 0x301210, 0x80900, 0x90800, 0x1801090, 0x1108090,
    0x81009010, 0x11009080, 0x123010, 0x122202, 0x808100, 0x818000, 0x1100818, 0x1081018,
    0x11001808, 0x9001810, 0x99996666, 0xff00ff00, 0xc3c33c3c, 0x96696996, 0x9000900, 0x81008100,
    0x3333cccc, 0x9010000, 0x81010000, 0x1090000, 0x1810000]

meta def choices := History.digits "
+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"

meta def expand (x y pattern : ℕ) : ℕ := Id.run do
  let mut row := 0
  let mut i := 0
  for z in [:128] do
    if z ≤ z ^^^ x && z ≤ z ^^^ y && z ≤ z ^^^ x ^^^ y then
      if pattern.testBit i then
        row := row ||| (1 <<< z) ||| (1 <<< (z ^^^ x)) |||
          (1 <<< (z ^^^ y)) ||| (1 <<< (z ^^^ x ^^^ y))
      i := i + 1
  return row

meta def decode : List ℕ × List ℕ × ℕ := Id.run do
  let mut masks := #[]
  let mut indices := Array.replicate 128 0
  let mut weights := 0
  let mut pos := 0
  for x in [:128] do
    for y in [x : 128] do
      let z := x ^^^ y
      if y > z then continue
      let k := choices[pos]!
      pos := pos + 1
      let mut p := k
      if k ≥ 60 then
        p := 60 + (k - 60) * 64 + choices[pos]!
        pos := pos + 1
      let m := expand x y patterns[p]!
      let j := masks.idxOf m
      if j = masks.size then
        masks := masks.push m
        let w := (List.range 128).countP m.testBit
        weights := weights ||| (w <<< (7 * j))
      for (a, b) in [(x, y), (x, z), (y, x), (y, z), (z, x), (z, y)] do
        indices := indices.modify a (· ||| (j <<< (10 * b)))
  let mut words := #[]
  for i in [:masks.size] do
    if i % 16 = 0 then words := words.push 0
    words := words.modify (i / 16) (· ||| (masks[i]! <<< (128 * (i % 16))))
  return (words.toList, indices.toList, weights)

end Data

/-- Sixteen 128-bit masks per word, ten bits per index and seven bits per count. -/
def table : List ℕ × List ℕ × ℕ := eval% Data.decode

def mask (i : ℕ) := slice (table.1[i / 16]?.getD 0) (i % 16) 128

def indexOfRow (x y : ℕ) := slice (table.2.1[x]?.getD 0) y 10

def weight (i : ℕ) := slice table.2.2 i 7

/-! ## Checking the selection -/

def row (x y : ℕ) := mask (indexOfRow x y)

/-- All out-neighbors of vertices below n in the mask m. -/
def successors (x m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if m.testBit n then row x n else 0) ||| successors x m n

/-- Translating the selected vectors by bit `b` swaps adjacent blocks
of length 2^b. The mask `low` selects the lower block of each pair. -/
def low (d : ℕ) := ((1 <<< 128) - 1) / ((1 <<< d) + 1)

def exchange (m d : ℕ) := ((m >>> d) &&& low d) ||| ((m &&& low d) <<< d)

def permute (m x : ℕ) : ℕ → ℕ
  | 0 => m
  | b + 1 =>
    let a := permute m x b
    if x.testBit b then exchange a (1 <<< b) else a

/-- Force equal masks to share the same three-step reachability test. -/
def third (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => successors x (successors x (m + 1) 128) 128

def valid (x y : ℕ) :=
  let m := row x y
  m == row y x && m == row x (x ^^^ y) && indexOfRow x y < 876 &&
    permute m x 7 == m && !(third x m).testBit y

def clean (m : ℕ) :=
  every (fun i => !m.testBit i || m &&& permute m i 7 == 0) 128

def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => m % 2 + bits n (m / 2)

def certified (i : ℕ) := clean (mask i) && bits 128 (mask i) == weight i

-- Check eight first coordinates at a time to limit kernel memory.
set_option maxHeartbeats 24000000 in
theorem checked (b : Fin 16) :
    every (fun x => every (valid (8 * b.val + x)) 128) 8 = true := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 12000000 in
theorem clean_masks (b : Fin 16) : every (fun i => certified (55 * b.val + i)) 55 = true := by
  fin_cases b <;> decide +kernel

set_option maxHeartbeats 9000000 in
theorem size : count (fun x => count (fun y => weight (indexOfRow x y)) 128) 128 = 764512 := by
  decide +kernel

end Shannon.Layer.Active.Selection.Seven
