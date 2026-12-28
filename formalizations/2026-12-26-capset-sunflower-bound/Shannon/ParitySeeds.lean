module

public import Shannon.ParityRecord
public import Shannon.ParityTriangle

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

private lemma marked {i j : ℕ} (h : i < 32) (g : j < 32) : sites (mark i j) = {i,j} := by
  have z : sites 0 = ∅ := by ext; simp [mem]
  rw [mark,append h,append g,z]
  rfl

def start (i j : ℕ) : Record :=
  if i < 32 ∧ j < 32 ∧ i ≠ j then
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
  if i < 32 ∧ j < 32 ∧ k < 32 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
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
  if i < 32 ∧ j < 32 ∧ k < 32 ∧ l < 32 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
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

end Shannon.Axial.Masks
