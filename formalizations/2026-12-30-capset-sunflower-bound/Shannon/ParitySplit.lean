module

public import Shannon.ParityRecord
public import Shannon.ParityJoin
public import Shannon.ParityTriple

@[expose] public section

/-!
# Joining disjoint sets of positions

One to three auxiliary positions interleave the two products in the
even arm. Their supporting contacts account for the additional cost.
The test for disjointness is on occurrences, so two copies of the same
factor can appear on opposite sides of the partition.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

def splitEven (b : Book) (s t : Record) (i j k l : ℕ) : Entry :=
  if ready s ∧ ready t ∧ s.x.level = 0 ∧ t.x.level = 0 ∧ s.x.bits &&& t.x.bits = 0 then
    let v := ratio b i
    let a := s.y.price
    let d := t.y.price
    let u := line b j (v*a+a*d) (a+v*d)
    let w := line b k (v*(s.x.price*t.x.price)) u
    ⟨s.x.bits ||| t.x.bits,0,Y b i * line b l w d⟩
  else blank

lemma Safe.splitEven {b : Book} {M : Market} {D : Table} {s t : Record}
    (hs : Safe b M D s) (ht : Safe b M D t) (i j k l : ℕ) :
    Good b M D 2 (Masks.splitEven b s t i j k l) := by
  unfold Masks.splitEven
  split
  next h =>
    obtain ⟨r,q,es,et,disj⟩ := h
    obtain ⟨x,a,hx,ha,X,A⟩ := hs.read r
    obtain ⟨y,d,hy,hd,Y,B⟩ := ht.read q
    have v := M.vratio b i
    have u := line_ok b M j ((v.mul ha).add (ha.mul hd)) (ha.add (v.mul hd))
    have w := line_ok b M k (v.mul (hx.mul hy)) u
    intro _
    refine ⟨_,(M.y b i).mul (line_ok b M l w hd),Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [join]
    exact Parity.Join.price (separate disj) (M.t i) (X.base es) (A.base es) (Y.base et) (B.base et)
  · exact Good.blank

def wide (b : Book) (s t : Record) (i j k l m n o p q r : ℕ) : Entry :=
  if ready s ∧ ready t ∧ s.x.level = 0 ∧ t.x.level = 0 ∧ s.x.bits &&& t.x.bits = 0 then
    let a := s.y.price
    let d := t.y.price
    let u := ratio b i
    let v := ratio b j
    let z := d * X b k
    let e := d * Y b k
    let h := line b m (line b l (u*v) u) v
    let f := line b n (u*v*(a+z)) (v*a+a*d+u*z)
    let g := line b o f (u*a+z*IY b j)
    let w := line b q (line b p g (a+e*h)) e
    ⟨s.x.bits ||| t.x.bits,0,Y b i * Y b j * line b r (s.x.price*t.x.price*h) w⟩
  else blank

lemma Safe.wide {b : Book} {M : Market} {D : Table} {s t : Record}
    (hs : Safe b M D s) (ht : Safe b M D t) (i j k l m n o p q r : ℕ) :
    Good b M D 2 (Masks.wide b s t i j k l m n o p q r) := by
  unfold Masks.wide
  split
  next h =>
    obtain ⟨rs,rt,es,et,disj⟩ := h
    obtain ⟨x,a,hx,ha,X,A⟩ := hs.read rs
    obtain ⟨y,d,hy,hd,Y,B⟩ := ht.read rt
    have u := M.vratio b i
    have v := M.vratio b j
    have z := hd.mul (M.x b k)
    have e := hd.mul (M.y b k)
    have h := line_ok b M m (line_ok b M l (u.mul v) u) v
    have f := line_ok b M n ((u.mul v).mul (ha.add z)) (((v.mul ha).add (ha.mul hd)).add (u.mul z))
    have g := line_ok b M o f ((u.mul ha).add (z.mul (M.iy b j)))
    have w := line_ok b M q (line_ok b M p g (ha.add (e.mul h))) e
    have paid := ((M.y b i).mul (M.y b j)).mul (line_ok b M r ((hx.mul hy).mul h) w)
    intro _
    refine ⟨_,paid,Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [join,← Parity.Triple.normalized _ _ _ hx.pos hy.pos hd.pos]
    exact Parity.Triple.price (separate disj) (M.t i) (M.t j) (M.t k)
      (X.base es) (A.base es) (Y.base et) (B.base et)
  · exact Good.blank

def double (b : Book) (s t : Record) (i j k l m n : ℕ) : Entry :=
  if ready s ∧ ready t ∧ s.x.level = 0 ∧ t.x.level = 0 ∧ s.x.bits &&& t.x.bits = 0 then
    let a := s.y.price
    let d := t.y.price
    let v := ratio b j
    let q := a * Y b i
    let z := a * X b i
    let f := line b k (a*d+v*z) (z+v*d)
    let w := line b m (line b l f (d+v*q)) q
    ⟨s.x.bits ||| t.x.bits,0,Y b j * line b n (v*(s.x.price*t.x.price)) w⟩
  else blank

lemma Safe.double {b : Book} {M : Market} {D : Table} {s t : Record}
    (hs : Safe b M D s) (ht : Safe b M D t) (i j k l m n : ℕ) :
    Good b M D 2 (Masks.double b s t i j k l m n) := by
  unfold Masks.double
  split
  next h =>
    obtain ⟨rs,rt,es,et,disj⟩ := h
    obtain ⟨x,a,hx,ha,X,A⟩ := hs.read rs
    obtain ⟨y,d,hy,hd,Y,B⟩ := ht.read rt
    have v := M.vratio b j
    have q := ha.mul (M.y b i)
    have z := ha.mul (M.x b i)
    have f := line_ok b M k ((ha.mul hd).add (v.mul z)) (z.add (v.mul hd))
    have w := line_ok b M m (line_ok b M l f (hd.add (v.mul q))) q
    intro _
    refine ⟨_,(M.y b j).mul (line_ok b M n (v.mul (hx.mul hy)) w),Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [join]
    exact Parity.Triple.pair_price (separate disj) (M.t i) (M.t j)
      (X.base es) (A.base es) (Y.base et) (B.base et)
  · exact Good.blank

end Shannon.Axial.Masks
