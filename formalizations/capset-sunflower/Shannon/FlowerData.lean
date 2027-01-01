module

public import Shannon.FlowerProduct

@[expose] public section

/-!
# Reading the sunflower certificate

Large integers occur in the exclusion proofs. Many have long runs of
bytes in common. At elaboration we expand these runs and read the
resulting integers. The kernel checks every layout and subtotal on
the expanded data. Neither check assumes anything about this encoding.
-/

namespace Shannon.Flower.Wide.Certificate

def runFormat (u : ℕ) : ℕ × ℕ :=
  if u % 2 = 0 then (9, 0) else if u % 64 = 63 then (43, 2) else (27, 1)

/-- An even instruction contains one byte. An odd instruction copies
a run at a given backward distance, possibly overlapping the output. -/
def expandBytes (n : ℕ) (s : String) : Array ℕ := Id.run do
  let mut a := #[]
  for u in History.inflate runFormat n s do
    if u % 2 = 0 then a := a.push (u / 2)
    else
      let d := 1 + (u >>> 6) % 2097152
      let len := 3 + (u >>> 1) % 32 + (u >>> 27)
      for _ in [:len] do
        a := a.push a[a.size - d]!
  return a

/-- Each integer has a one- or two-byte length followed by its bytes,
most significant first. A zero length represents zero. -/
def readValues (bytes : Array ℕ) : List ℕ := Id.run do
  let mut left := 0
  let mut value := 0
  let mut high := 0
  let mut a := []
  for b in bytes do
    if left = 0 then
      if 128 ≤ b then
        high := b - 128
        continue
      left := 128 * high + b
      high := 0
    else
      value := 256 * value + b
      left := left - 1
    if left = 0 then
      a := value :: a
      value := 0
  return a.reverse

def numbers (n : ℕ) (s : String) := readValues (expandBytes n s)

/-- The low 57 bits of an instruction describe an operation and its inputs.
The rest contains the exclusion proof. We store the eight low bytes by
column, then the variable-length proofs, in the same order. -/
def programs (lengths : List ℕ) (count : ℕ) (s : String) : Array (List ℕ) := Id.run do
  let a := expandBytes count s
  let n := lengths.sum
  let proofs := readValues (a.extract (8 * n) a.size)
  let mut index := 0
  let mut rest := proofs
  let mut out := #[]
  for len in lengths do
    let mut code := []
    for high in rest.take len do
      let mut low := 0
      for k in [:8] do
        low := low + (a[k * n + index]! <<< (8 * k))
      code := (low + (high <<< 57)) :: code
      index := index + 1
    rest := rest.drop len
    out := out.push code.reverse
  return out

/-- Tables of fixed-width fields are stored in one integer, low field first. -/
def fields (width n : ℕ) (s : String) : ℕ :=
  (numbers n s).foldr (fun a z => a + (z <<< width)) 0

/-- The contact index takes eleven bits and the selector takes twelve.
The remaining bits give the multiplicity of the comparison. -/
def comparisons (g : Kind) (xs : List ℕ) : List (ℕ × Basic) :=
  xs.map fun x => (x >>> 23, .compare g (x % 2048) ((x >>> 11) % 4096))

/-- Each row lists the sites, the multiplicity and one selector per form. -/
def readRows (width : ℕ) : ℕ → List ℕ → List Product.Row
  | n + 1, s :: w :: xs => ⟨s, w, xs.take width⟩ :: readRows width n (xs.drop width)
  | _, _ => []

open Shannon.Flower.Stream

/-- A group of comparisons together with its contribution to the proof. -/
abbrev Subtotal (b : Book) := {t : Bill // Checked b t}

def subtotal {b : Book} {a : Bill} (h : Checked b a) (p : Pages.Summary)
    (ok : agrees a (Pages.read p) = true) : Subtotal b :=
  ⟨_, h.freeze ok⟩

def Subtotal.add {b : Book} (x y : Subtotal b) : Subtotal b :=
  ⟨x.val.add y.val, x.property.plus y.property⟩

end Shannon.Flower.Wide.Certificate
