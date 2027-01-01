module

public import Shannon.History
public import Shannon.ParitySeeds

@[expose] public section

/-!
# Checking the odd and even parity classes

Each instruction computes an odd and an even estimate. Before using
a pair, `ready` checks that the masks are nonempty and both estimates
refer to the same sites and block count.

The low hexadecimal digit selects the rule. Tag 4 starts the two
estimates on a pair of sites. All other instructions give a pivot
for the odd class, then a rule for the even class.

A pivot specifies a supporting line (10 bits), a site (6 bits) and
a distance back into the history. Site 63 skips a number of blocks
equal to the line index plus one.

* Tags 0–3 give two distances and two lines. Each parent lacks at
  most one site of their union, so the two masks determine the sites.
  Tags 12–15 look up both lines from one 11-bit index.
* Tags 5 and 6 start the even class on three or four sites. Tags 7
  and 8 join disjoint blocks with two or three auxiliary sites.
* Tags 9 and 10 reuse one parent for both classes. Tag 9 adds the
  same site twice and tag 10 makes the same jump twice. Tag 11 uses
  the rule for tag 9 with the shorter encoding of the two lines.

The encoding only proposes pivots. Even an incorrect guess of a site
has to pass the checks in `extend` and `ready`.
`execute_ok` checks one instruction against the earlier records.
`replay_safe` propagates this invariant through the program. The path
to the deleted word is checked separately in `ParityPairs`.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (D : Table) (a : History Record)

def first (u : ℕ) :=
  extend b D .odd (a.get (u >>> 16)) ((u >>> 10) % 64) (u % 1024)

def second (u : ℕ) : ℕ → Entry
  | 5 => three b D (u % 32) ((u >>> 5) % 32) ((u >>> 10) % 32) (u >>> 15)
  | 6 => four b D (u % 32) ((u >>> 5) % 32) ((u >>> 10) % 32) ((u >>> 15) % 32) (u >>> 20)
  | 7 => double b (a.get (u % 16384)) (a.get ((u >>> 14) % 16384))
      ((u >>> 28) % 1024) ((u >>> 38) % 1024) ((u >>> 48) % 1024)
      ((u >>> 58) % 1024) ((u >>> 68) % 1024) (u >>> 78)
  | 8 => wide b (a.get (u % 16384)) (a.get ((u >>> 14) % 16384))
      ((u >>> 28) % 1024) ((u >>> 38) % 1024) ((u >>> 48) % 1024) ((u >>> 58) % 1024)
      ((u >>> 68) % 1024) ((u >>> 78) % 1024) ((u >>> 88) % 1024) ((u >>> 98) % 1024)
      ((u >>> 108) % 1024) (u >>> 118)
  | _ => extend b D .even (a.get (u >>> 16)) ((u >>> 10) % 64) (u % 1024)

def distanceBits : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | _ => 14

def width (u : ℕ) : ℕ :=
  let d := distanceBits ((u >>> 4) % 4)
  match u % 16 with
  | 4 => 14
  | 5 => 59
  | 6 => 64
  | 7 => 122
  | 8 => 162
  | 9 => 32 + d
  | 10 => 16 + d
  | 11 => 23 + d
  | t => (if t < 4 then 26 else 17) + distanceBits (t % 4) + d

/-- Instructions with similar line indices share a frequency table. -/
def decodeSteps := History.inflate fun u =>
  let tag := u % 16
  (width u, if tag < 4 then 0 else if tag ≥ 12 then 1 else tag)

def newSite (x y : ℕ) :=
  let extra := (x ||| y) - x
  if extra = 0 then 63 else extra.log2

/-- The same pairs of supporting lines recur across programs.
The soundness proof allows any table of pairs. -/
def pivots (bits lines : ℕ → ℕ) (u : ℕ) : ℕ × ℕ :=
  let t := u % 16
  let x := u >>> 6
  let v := if t < 11 then x else ((x >>> 11) <<< 20) + lines (x % 2048)
  let k := v % 1024
  if t = 9 ∨ t = 11 then
    let p := (v >>> 20) <<< 10
    (p + k, p + ((v >>> 10) % 1024))
  else if t = 10 then
    let p := ((v >>> 10) <<< 16) + 63 * 1024 + k
    (p, p)
  else if 5 ≤ t ∧ t ≤ 8 then ((u >>> 4) % 2 ^ 30, u >>> 34)
  else
    let n := distanceBits (t % 4)
    let w := v >>> 20
    let l := (v >>> 10) % 1024
    let i := w % 2 ^ n
    let j := w >>> n
    let x := bits i
    let y := bits j
    ((i <<< 16) + newSite x y * 1024 + k, (j <<< 16) + newSite y x * 1024 + l)

/-- Resolve the table references and the proposed sites before the kernel
checks the program. A noninitial instruction has a four-bit tag, a
30-bit odd pivot and an even pivot in the remaining bits. -/
def inflate (lines : ℕ → ℕ) (n : ℕ) (s : String) : List ℕ := Id.run do
  let mut masks := History.nil 0
  let mut steps := []
  for u in decodeSteps n s do
    let (v, bits) := if u % 16 == 4 then
        (u, mark ((u >>> 4) % 32) ((u >>> 9) % 32))
      else
        let (x, y) := pivots masks.get lines u
        let j := (x >>> 10) % 64
        let r := masks.get (x >>> 16)
        (u % 16 + (x <<< 4) + (y <<< 34), if j < 63 then r ||| 2 ^ j else r)
    masks := masks.push bits
    steps := v :: steps
  return steps.reverse

def execute (u : ℕ) : Record :=
  if u % 16 = 4 then start b D ((u >>> 4) % 32) ((u >>> 9) % 32) else
    ⟨first b D a ((u >>> 4) % 2 ^ 30), second b D a (u >>> 34) (u % 16)⟩

variable {b D a} {M : Market}

lemma second_ok (h : a.Safe (Safe b M D)) (u v : ℕ) :
    Good b M D 2 (second b D a u v) := by
  unfold second
  split
  · exact three_ok b M D _ _ _ _
  · exact four_ok b M D _ _ _ _ _
  · exact (h.get _).double (h.get _) _ _ _ _ _ _
  · exact (h.get _).wide (h.get _) _ _ _ _ _ _ _ _ _ _
  · exact (h.get _).extend .even _ _

lemma execute_ok (h : a.Safe (Safe b M D)) (u : ℕ) : Safe b M D (execute b D a u) := by
  dsimp only [execute]
  split
  · exact start_ok b M D _ _
  · exact ⟨(h.get _).extend .odd _ _, second_ok h _ _⟩

def replay (b : Book) (D : Table) (steps : List ℕ) :=
  steps.foldl (fun s u => s.push (execute b D s u)) (History.nil empty)

theorem replay_safe (b : Book) (M : Market) (D : Table) (steps : List ℕ) :
    (replay b D steps).Safe (Safe b M D) :=
  (History.safe_nil (P := Safe b M D) Safe.empty).run (execute b D) execute_ok steps

end Shannon.Axial.Masks
