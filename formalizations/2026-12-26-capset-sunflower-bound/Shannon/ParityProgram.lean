module

public import Shannon.History
public import Shannon.ParitySeeds
public import Shannon.ParitySplit

@[expose] public section

/-!
# Replay of parity comparisons

Each instruction stores one odd and one even estimate. The last
hex digit selects a pivot, a starting pair, a triangle on three or four
sites, or a disjoint union. A pivot uses a 12-bit backward distance,
a 6-bit position (32 denotes a block), and a 10-bit supporting line.
The tag and odd pivot occupy the low 32 bits of the instruction.
The even estimate starts at bit 32. A starting pair needs just two
5-bit positions after its tag. A union uses two backward distances,
one or three auxiliary contacts, then the supporting lines in
evaluation order.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (D : Table) (a : History Record)

def first (u : ℕ) :=
  odd b D (a.get (u%4096)) ((u >>> 12)%64) ((u >>> 18)%1024)

def second (u : ℕ) : ℕ → Entry
  | 0 => even b D (a.get (u%4096)) ((u >>> 12)%64) (u >>> 18)
  | 2 => three b D (u%32) ((u >>> 5)%32) ((u >>> 10)%32) (u >>> 15)
  | 3 => four b D (u%32) ((u >>> 5)%32) ((u >>> 10)%32) ((u >>> 15)%32) (u >>> 20)
  | 4 => splitEven b (a.get (u%4096)) (a.get ((u >>> 12)%4096))
      ((u >>> 24)%1024) ((u >>> 34)%1024) ((u >>> 44)%1024) (u >>> 54)
  | _ => wide b (a.get (u%4096)) (a.get ((u >>> 12)%4096))
      ((u >>> 24)%1024) ((u >>> 34)%1024) ((u >>> 44)%1024) ((u >>> 54)%1024)
      ((u >>> 64)%1024) ((u >>> 74)%1024) ((u >>> 84)%1024) ((u >>> 94)%1024)
      ((u >>> 104)%1024) (u >>> 114)

def execute (u : ℕ) : Record :=
  if u%16 = 1 then start b D ((u >>> 4)%32) ((u >>> 9)%32) else
    ⟨first b D a (u >>> 4),second b D a (u >>> 32) (u%16)⟩

variable {b D a} {M : Market}

lemma second_ok (h : a.Safe (Safe b M D)) (u v : ℕ) :
    Good b M D 2 (second b D a u v) := by
  unfold second
  split
  · exact (h.get _).even _ _
  · exact three_ok b M D _ _ _ _
  · exact four_ok b M D _ _ _ _ _
  · exact (h.get _).splitEven (h.get _) _ _ _ _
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
