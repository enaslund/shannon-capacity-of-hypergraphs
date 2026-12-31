module

public import Shannon.ParityPrices

@[expose] public section

/-!
# Checking the recursion on parity classes

An entry gives the active positions, the number of blocks and one
price. Entries for the odd and even classes may use different last
positions. Before applying a rule to both, check that their positions
and block counts agree. A zero mask denotes a failed check and cannot
be used as a premise.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

structure Entry where
  bits : ℕ
  level : ℕ
  price : Price

structure Record where
  x : Entry
  y : Entry

def blank : Entry := ⟨0,0,N 1⟩
def empty : Record := ⟨blank,blank⟩

variable {b : Book} {M : Market} {D : Table} {r : Record}

def Good (b : Book) (M : Market) (D : Table) (k : Parity.Digit) (e : Entry) :=
  e.bits ≠ 0 → ∃ x, M.Valid b e.price x ∧
    Parity.Claim M.V (board M D) 63 D.block (sites e.bits) k e.level x

def Safe (b : Book) (M : Market) (D : Table) (r : Record) :=
  Good b M D 1 r.x ∧ Good b M D 2 r.y

lemma Good.blank {k : Parity.Digit} : Good b M D k Masks.blank := by simp [Good,Masks.blank]
lemma Safe.empty : Safe b M D Masks.empty := ⟨Good.blank,Good.blank⟩

def ready (r : Record) :=
  r.x.bits != 0 && r.x.bits == r.y.bits && r.x.level == r.y.level

lemma Safe.read (h : Safe b M D r) (e : ready r) :
    ∃ x y, M.Valid b r.x.price x ∧ M.Valid b r.y.price y ∧
      Parity.Claim M.V (board M D) 63 D.block (sites r.x.bits) 1 r.x.level x ∧
      Parity.Claim M.V (board M D) 63 D.block (sites r.x.bits) 2 r.x.level y := by
  simp only [ready,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  obtain ⟨⟨ne,t⟩,s⟩ := e
  obtain ⟨x,hx,X⟩ := h.1 ne
  obtain ⟨y,hy,Y⟩ := h.2 (t ▸ ne)
  rw [← t,← s] at Y
  exact ⟨x,y,hx,hy,X,Y⟩

variable (b D)

def odd (r : Record) (j k : ℕ) : Entry :=
  if ready r then
    if j < 63 then
      if r.x.bits.testBit j then blank else
        let d := (D.atSite j).total b
        ⟨r.x.bits ||| 2^j,r.x.level,line b k (d*r.y.price) (r.x.price+d*D.price^r.x.level)⟩
    else ⟨r.x.bits,r.x.level+(k+1),moveX b D k r.x.level r.x.price r.y.price⟩
  else blank

def even (r : Record) (j k : ℕ) : Entry :=
  if ready r then
    if j < 63 then
      if r.x.bits.testBit j then blank else
        let f := D.atSite j
        let v := if f.isTrit then triple b k (f.weight b*r.x.price) r.y.price
          else line b k (f.total b*r.x.price) r.y.price
        ⟨r.x.bits ||| 2^j,r.x.level,v⟩
    else ⟨r.x.bits,r.x.level+(k+1),moveY b D k r.x.level r.x.price r.y.price⟩
  else blank

def close (r : Record) : Price :=
  if ready r then settle b D r.x.bits r.x.level r.x.price r.y.price else N 1

variable {b D}

lemma Safe.odd (h : Safe b M D r) (j k : ℕ) : Good b M D 1 (Masks.odd b D r j k) := by
  unfold Masks.odd
  split
  next e =>
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read e
    split
    next hw =>
      split
      · exact Good.blank
      next ht =>
        have hj : j ∉ sites r.x.bits := fun t => ht (mem.mp t).2
        have d := (D.atSite j).total_ok b M
        intro _
        refine ⟨_,line_ok b M k (d.mul hy) (hx.add (d.mul (center_ok b M D _))),?_⟩
        dsimp only
        rw [append hw]
        exact Parity.Claim.odd hj hw X Y
    · exact fun _ => ⟨_,moveX_ok b M D k _ hx hy,(X.blocks Y _).1⟩
  · exact Good.blank

lemma Safe.even (h : Safe b M D r) (j k : ℕ) : Good b M D 2 (Masks.even b D r j k) := by
  unfold Masks.even
  split
  next e =>
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read e
    split
    next hw =>
      split
      · exact Good.blank
      next ht =>
        have hj : j ∉ sites r.x.bits := fun t => ht (mem.mp t).2
        dsimp only
        split
        next flag =>
          have tr : (board M D j).trit := ((D.atSite j).flag M).trans flag
          intro _
          refine ⟨_,triple_ok b M k (((D.atSite j).weight_ok b M).mul hx) hy,?_⟩
          dsimp only
          rw [append hw]
          exact Parity.Claim.trit hj hw tr X Y
        · intro _
          refine ⟨_,line_ok b M k (((D.atSite j).total_ok b M).mul hx) hy,?_⟩
          dsimp only
          rw [append hw]
          exact Parity.Claim.even hj hw X Y
    · exact fun _ => ⟨_,moveY_ok b M D k _ hx hy,(X.blocks Y _).2⟩
  · exact Good.blank

lemma Safe.close (h : Safe b M D r) : M.Valid b (Masks.close b D r) 1 := by
  unfold Masks.close
  split
  next e =>
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read e
    exact settle_ok b M D hx hy X Y
  · exact M.one b

end Shannon.Axial.Masks
