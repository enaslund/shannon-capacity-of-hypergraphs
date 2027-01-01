module

public import Capflower.ParityTable
public import Capflower.Triangle

@[expose] public section

/-!
# Two prices for the same set of positions

The odd and nonempty even classes can have different last positions.
We keep their prices in separate entries and check the two sets of
positions agree each time we combine them. A zero mask is a failed check.
-/

namespace Shannon.Capflower.Masks
open Tensor Target Tangent Axial

structure Entry where
  bits : ℕ
  price : Price

structure Record where
  x : Entry
  y : Entry

def blank : Entry := ⟨0,N 1⟩
def empty : Record := ⟨blank,blank⟩

variable {b : Book} {M : Market} {D : Table} {r : Record}

def Good (b : Book) (M : Market) (D : Table) (k : Parity.Digit) (e : Entry) :=
  e.bits ≠ 0 → ∃ x, M.Valid b e.price x ∧
    Parity.Price M.V (board M D) (sites e.bits) k x

def Safe (b : Book) (M : Market) (D : Table) (r : Record) :=
  Good b M D 1 r.x ∧ Good b M D 2 r.y

lemma Good.blank {k : Parity.Digit} : Good b M D k Masks.blank := by simp [Good,Masks.blank]
lemma Safe.empty : Safe b M D Masks.empty := ⟨Good.blank,Good.blank⟩

def ready (r : Record) :=
  r.x.bits != 0 && r.x.bits == r.y.bits

lemma Safe.read (h : Safe b M D r) (e : ready r) :
    ∃ x y, M.Valid b r.x.price x ∧ M.Valid b r.y.price y ∧
      Parity.Price M.V (board M D) (sites r.x.bits) 1 x ∧
      Parity.Price M.V (board M D) (sites r.x.bits) 2 y := by
  simp only [ready,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  obtain ⟨ne,t⟩ := e
  obtain ⟨x,hx,X⟩ := h.1 ne
  obtain ⟨y,hy,Y⟩ := h.2 (t ▸ ne)
  rw [← t] at Y
  exact ⟨x,y,hx,hy,X,Y⟩

variable (b D)

/-- Append position j. The supporting line k is used for the desired class. -/
def step (r : Record) (j k : ℕ) : Record :=
  if ready r ∧ j < 32 ∧ ¬ r.x.bits.testBit j then
    let f := D.atSite j
    let m := r.x.bits ||| 2^j
    let u := line b k (f.total b * r.y.price) (r.x.price + f.total b)
    let v := if f.isTrit then triple b k (f.weight b * r.x.price) r.y.price
             else line b k (f.total b * r.x.price) r.y.price
    ⟨⟨m,u⟩,⟨m,v⟩⟩
  else empty

def close (r : Record) : Price :=
  if ready r then
    (half (Price.direct (ref b) 5) + half (r.x.price + r.y.price)) * discount b D r.x.bits 32
  else N 1

variable {b D}

lemma Safe.step (h : Safe b M D r) (j k : ℕ) : Safe b M D (Masks.step b D r j k) := by
  unfold Masks.step
  split
  next valid =>
    obtain ⟨e,hw,ht⟩ := valid
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read e
    have hj : j ∉ sites r.x.bits := fun t => ht (mem.mp t).2
    have d := (D.atSite j).total_ok b M
    constructor
    · intro _
      refine ⟨_,line_ok b M k (d.mul hy) (hx.add d),?_⟩
      dsimp only
      rw [append hw]
      exact Parity.odd_step hj X Y
    · intro _
      dsimp only
      rw [append hw]
      split
      next flag =>
        have tr : (board M D j).trit := ((D.atSite j).flag M).trans flag
        exact ⟨_,triple_ok b M k (((D.atSite j).weight_ok b M).mul hx) hy,Parity.trit_step hj tr X Y⟩
      · exact ⟨_,line_ok b M k (d.mul hx) hy,Parity.even_step hj X Y⟩
  · exact Safe.empty

lemma Safe.close (h : Safe b M D r) : M.Valid b (Masks.close b D r) 1 := by
  unfold Masks.close
  split
  next e =>
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read e
    have H := (signed_bound M.V one_pos X.pos Y.pos).trans (Parity.close X Y)
    rw [mul_one] at H
    have p := ((half_ok b M (M.width b)).add (half_ok b M (hx.add hy))).mono H
    exact (p.mul (discount_ok b M D r.x.bits 32)).mono (mul_inv_cancel₀ p.pos.ne').le
  · exact M.one b

end Shannon.Capflower.Masks
