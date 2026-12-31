module

public import Shannon.History
public import Shannon.ParitySeeds
public import Shannon.ParitySplit

@[expose] public section

/-!
# Replay of parity comparisons

Each instruction stores one odd and one even estimate. The last
hex digit selects a pivot, a starting pair, a triangle on three or four
sites, or a disjoint union. Tag 6 extends a residual block by a matching
on three new positions. A pivot uses a 14-bit backward distance,
a 6-bit position (63 denotes a block), and a 10-bit supporting line.
The tag and odd pivot occupy the low 34 bits of the instruction.
The even estimate starts at bit 34. A starting pair needs just two
5-bit positions after its tag. A union uses two backward distances,
one to three auxiliary contacts, then the supporting lines in
evaluation order. At position 63 the supporting line field stores
one less than the number of blocks. Tag 5 uses two fresh sites and a
residual block, with the top bit selecting the ternary comparison.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (D : Table) (a : History Record)

def first (u : ℕ) :=
  odd b D (a.get (u%16384)) ((u >>> 14)%64) ((u >>> 20)%1024)

def second (u : ℕ) : ℕ → Entry
  | 0 => even b D (a.get (u%16384)) ((u >>> 14)%64) (u >>> 20)
  | 2 => three b D (u%32) ((u >>> 5)%32) ((u >>> 10)%32) (u >>> 15)
  | 3 => four b D (u%32) ((u >>> 5)%32) ((u >>> 10)%32) ((u >>> 15)%32) (u >>> 20)
  | 4 => splitEven b (a.get (u%16384)) (a.get ((u >>> 14)%16384))
      ((u >>> 28)%1024) ((u >>> 38)%1024) ((u >>> 48)%1024) (u >>> 58)
  | 5 => pairedSites b D (a.get (u%16384)) ((u >>> 14)%32) ((u >>> 19)%32)
      ((u >>> 24)%1024) ((u >>> 34)%1024) (u.testBit 44)
  | 6 => matching b D (a.get (u%16384)) ((u >>> 14)%32) ((u >>> 19)%32) ((u >>> 24)%32)
      ((u >>> 29)%1024) (u >>> 39)
  | 7 => double b (a.get (u%16384)) (a.get ((u >>> 14)%16384))
      ((u >>> 28)%1024) ((u >>> 38)%1024) ((u >>> 48)%1024)
      ((u >>> 58)%1024) ((u >>> 68)%1024) (u >>> 78)
  | _ => wide b (a.get (u%16384)) (a.get ((u >>> 14)%16384))
      ((u >>> 28)%1024) ((u >>> 38)%1024) ((u >>> 48)%1024) ((u >>> 58)%1024)
      ((u >>> 68)%1024) ((u >>> 78)%1024) ((u >>> 88)%1024) ((u >>> 98)%1024)
      ((u >>> 108)%1024) (u >>> 118)

def execute (u : ℕ) : Record :=
  if u%16 = 1 then start b D ((u >>> 4)%32) ((u >>> 9)%32) else
    ⟨first b D a (u >>> 4),second b D a (u >>> 34) (u%16)⟩

variable {b D a} {M : Market}

lemma second_ok (h : a.Safe (Safe b M D)) (u v : ℕ) :
    Good b M D 2 (second b D a u v) := by
  unfold second
  split
  · exact (h.get _).even _ _
  · exact three_ok b M D _ _ _ _
  · exact four_ok b M D _ _ _ _ _
  · exact (h.get _).splitEven (h.get _) _ _ _ _
  · exact (h.get _).pairedSites _ _ _ _ _
  · exact (h.get _).matching _ _ _ _ _
  · exact (h.get _).double (h.get _) _ _ _ _ _ _
  · exact (h.get _).wide (h.get _) _ _ _ _ _ _ _ _ _ _

lemma execute_ok (h : a.Safe (Safe b M D)) (u : ℕ) : Safe b M D (execute b D a u) := by
  unfold execute
  split
  · exact start_ok b M D _ _
  · exact ⟨(h.get _).odd _ _,second_ok h _ _⟩

def price (b : Book) (D : Table) (l : List ℕ) :=
  let a := l.foldl (fun s u => s.push (execute b D s u)) (History.nil empty)
  close b D (a.get 0)

theorem valid (b : Book) (M : Market) (D : Table) (l : List ℕ) : M.Valid b (price b D l) 1 := by
  have h := (History.safe_nil (P := Safe b M D) Safe.empty).run (execute b D) execute_ok l
  exact (h.get 0).close

end Shannon.Axial.Masks
