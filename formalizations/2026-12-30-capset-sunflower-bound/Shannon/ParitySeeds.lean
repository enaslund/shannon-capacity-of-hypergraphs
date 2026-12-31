module

public import Shannon.ParityRecord
public import Shannon.ParityTriangle
public import Shannon.ParityMatching

@[expose] public section

/-!
# Starting entries on at most four sites

Two sites give both parities. On three or four sites the even arm
can also be started with a triangle. The order of the indices specifies
which two of the three color classes are averaged.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (M : Market) (D : Table)

def mark (i j : ℕ) := (0 ||| 2^j) ||| 2^i

private lemma marked {i j : ℕ} (h : i < 63) (g : j < 63) : sites (mark i j) = {i,j} := by
  have z : sites 0 = ∅ := by ext; simp [mem]
  rw [mark,append h,append g,z]
  rfl

def start (i j : ℕ) : Record :=
  if i < 63 ∧ j < 63 ∧ i ≠ j then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    ⟨⟨mark i j,0,x+y⟩,⟨mark i j,0,x*y⟩⟩
  else empty

lemma start_ok (i j : ℕ) : Safe b M D (start b D i j) := by
  unfold start
  split
  next h =>
    obtain ⟨hi,hj,ne⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    constructor
    · intro _
      refine ⟨_,x.add y,Parity.Claim.start (small _) ?_⟩
      dsimp only
      rw [marked hi hj]
      exact Parity.two_odd M.V (board M D) ne
    · intro _
      refine ⟨_,x.mul y,Parity.Claim.start (small _) ?_⟩
      dsimp only
      rw [marked hi hj]
      exact Parity.two_even M.V (board M D) ne
  · exact Safe.empty

def triangle (k : ℕ) (x y z : Price) := triple b k (half (x+y)) z

private lemma triangle_ok (k : ℕ) {x y z : Price} {a c d : ℝ}
    (hx : M.Valid b x a) (hy : M.Valid b y c) (hz : M.Valid b z d) :
    M.Valid b (triangle b k x y z) (K M.V a c d) :=
  (triple_ok b M k (half_ok b M (hx.add hy)) hz).mono (balance M.V hx.pos.le hy.pos.le hz.pos)

def three (i j k p : ℕ) : Entry :=
  if i < 63 ∧ j < 63 ∧ k < 63 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    let z := (D.atSite k).total b
    ⟨mark j k ||| 2^i,0,triangle b p (x*y) (x*z) (y*z)⟩
  else blank

lemma three_ok (i j k p : ℕ) : Good b M D 2 (three b D i j k p) := by
  unfold three
  split
  next h =>
    obtain ⟨hi,hj,hk,a,c,d⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    have z := (D.atSite k).total_ok b M
    intro _
    refine ⟨_,triangle_ok b M p (x.mul y) (x.mul z) (y.mul z),Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [append hi,marked hj hk]
    exact Parity.three M.V (board M D) a c d
  · exact Good.blank

def four (i j k l p : ℕ) : Entry :=
  if i < 63 ∧ j < 63 ∧ k < 63 ∧ l < 63 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    let z := (D.atSite k).total b
    let t := (D.atSite l).total b
    ⟨(mark k l ||| 2^j) ||| 2^i,0,triangle b p (x*y+z*t) (x*z+y*t) (x*t+y*z)⟩
  else blank

lemma four_ok (i j k l p : ℕ) : Good b M D 2 (four b D i j k l p) := by
  unfold four
  split
  next h =>
    obtain ⟨hi,hj,hk,hl,a,c,d,e,f,g⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    have z := (D.atSite k).total_ok b M
    have t := (D.atSite l).total_ok b M
    intro _
    refine ⟨_,triangle_ok b M p ((x.mul y).add (z.mul t)) ((x.mul z).add (y.mul t))
      ((x.mul t).add (y.mul z)),Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [append hi,append hj,marked hk hl]
    exact Parity.four M.V (board M D) a c d e f g
  · exact Good.blank

/-- Use the residual class as the fourth vertex instead of a fresh position. -/
def matching (r : Record) (i j k p q : ℕ) : Entry :=
  if ready r ∧ i < 63 ∧ j < 63 ∧ k < 63 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ¬r.x.bits.testBit i ∧ ¬r.x.bits.testBit j ∧ ¬r.x.bits.testBit k then
    let a := (D.atSite i).total b
    let c := (D.atSite j).total b
    let d := (D.atSite k).total b
    let z := D.price ^ r.x.level
    let t := triangle b p (a*r.x.price+c*(d*z)) (c*r.x.price+a*(d*z)) (d*r.x.price+a*(c*z))
    ⟨((r.x.bits ||| 2^k) ||| 2^j) ||| 2^i,r.x.level,line b q t r.y.price⟩
  else blank

lemma Safe.matching {b : Book} {M : Market} {D : Table} {r : Record}
    (h : Safe b M D r) (i j k p q : ℕ) : Good b M D 2 (Masks.matching b D r i j k p q) := by
  unfold Masks.matching
  split
  next e =>
    obtain ⟨z,hi,hj,hk,ij,ik,jk,ui,uj,uk⟩ := e
    obtain ⟨x,y,X,Y,hx,hy⟩ := h.read z
    have a := (D.atSite i).total_ok b M
    have c := (D.atSite j).total_ok b M
    have d := (D.atSite k).total_ok b M
    have w := center_ok b M D r.x.level
    have t := triangle_ok b M p ((a.mul X).add (c.mul (d.mul w)))
      ((c.mul X).add (a.mul (d.mul w))) ((d.mul X).add (a.mul (c.mul w)))
    intro _
    refine ⟨_,line_ok b M q t Y,?_⟩
    dsimp only
    rw [append hi,append hj,append hk]
    exact Parity.Matching.normalized (by simp [ij,ik,mem,ui]) (by simp [jk,mem,uj])
      (by simp [mem,uk]) hi hj hk hx hy
  · exact Good.blank

def pairedSites (r : Record) (i j p q : ℕ) (tr : Bool) : Entry :=
  if ready r ∧ i < 63 ∧ j < 63 ∧ i ≠ j ∧ ¬r.x.bits.testBit i ∧ ¬r.x.bits.testBit j then
    let a := (D.atSite i).total b
    let c := (D.atSite j).total b
    let x := a*r.x.price
    let y := c*r.x.price
    let z := a*c*D.price^r.x.level
    let v := if tr then line b q (triangle b p x y z) r.y.price
      else line b q (x+y) (r.y.price+z)
    ⟨(r.x.bits ||| 2^j) ||| 2^i,r.x.level,v⟩
  else blank

lemma Safe.pairedSites {b : Book} {M : Market} {D : Table} {r : Record}
    (h : Safe b M D r) (i j p q : ℕ) (tr : Bool) :
    Good b M D 2 (Masks.pairedSites b D r i j p q tr) := by
  unfold Masks.pairedSites
  split
  next e =>
    obtain ⟨z,hi,hj,ij,ui,uj⟩ := e
    obtain ⟨x,y,X,Y,hx,hy⟩ := h.read z
    have a := (D.atSite i).total_ok b M
    have c := (D.atSite j).total_ok b M
    have w := (a.mul c).mul (center_ok b M D r.x.level)
    intro _
    have t := Parity.Matching.pairNormalized tr (by simp [ij,mem,ui]) (by simp [mem,uj])
      hi hj hx hy
    refine ⟨Parity.Matching.pairValue M.V tr (board M D i).total (board M D j).total x y
      (D.block.q^r.x.level),?_,?_⟩
    · cases tr
      · exact line_ok b M q ((a.mul X).add (c.mul X)) (Y.add w)
      · exact line_ok b M q (triangle_ok b M p (a.mul X) (c.mul X) w) Y
    · dsimp only
      rw [append hi,append hj]
      exact t
  · exact Good.blank

end Shannon.Axial.Masks
