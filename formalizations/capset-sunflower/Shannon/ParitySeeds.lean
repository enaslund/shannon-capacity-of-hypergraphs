module

public import Shannon.ParityTable
public import Shannon.ParityStart
public import Shannon.ParityTriple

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

def mark (i j : ℕ) := (0 ||| 2 ^ j) ||| 2 ^ i

private lemma marked {i j : ℕ} (h : i < 63) (g : j < 63) : sites (mark i j) = {i, j} := by
  have z : sites 0 = ∅ := by ext; simp [mem]
  rw [mark, append h, append g, z]
  rfl

def start (i j : ℕ) : Record :=
  if i < 63 ∧ j < 63 ∧ i ≠ j then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    ⟨⟨mark i j, 0, x + y⟩, ⟨mark i j, 0, x * y⟩⟩
  else empty

lemma start_ok (i j : ℕ) : Safe b M D (start b D i j) := by
  unfold start
  split
  next h =>
    obtain ⟨hi, hj, ne⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    constructor
    · intro _
      refine ⟨_, x.add y, Parity.Claim.start (small _) ?_⟩
      dsimp only
      rw [marked hi hj]
      exact Parity.two_odd M.V (board M D) ne
    · intro _
      refine ⟨_, x.mul y, Parity.Claim.start (small _) ?_⟩
      dsimp only
      rw [marked hi hj]
      exact Parity.two_even M.V (board M D) ne
  · exact Safe.empty

def triangle (k : ℕ) (x y z : Price) := triple b k (half (x + y)) z

private lemma triangle_ok (k : ℕ) {x y z : Price} {a c d : ℝ}
    (hx : M.Valid b x a) (hy : M.Valid b y c) (hz : M.Valid b z d) :
    M.Valid b (triangle b k x y z) (K M.V a c d) :=
  (triple_ok b M k (half_ok b M (hx.add hy)) hz).mono (K_balance M.V hx.pos.le hy.pos.le hz.pos.le)

def three (i j k p : ℕ) : Entry :=
  if i < 63 ∧ j < 63 ∧ k < 63 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    let z := (D.atSite k).total b
    ⟨mark j k ||| 2 ^ i, 0, triangle b p (x * y) (x * z) (y * z)⟩
  else blank

lemma three_ok (i j k p : ℕ) : Good b M D 2 (three b D i j k p) := by
  unfold three
  split
  next h =>
    obtain ⟨hi, hj, hk, a, c, d⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    have z := (D.atSite k).total_ok b M
    intro _
    refine ⟨_, triangle_ok b M p (x.mul y) (x.mul z) (y.mul z), Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [append hi, marked hj hk]
    exact Parity.three M.V (board M D) a c d
  · exact Good.blank

def four (i j k l p : ℕ) : Entry :=
  if i < 63 ∧ j < 63 ∧ k < 63 ∧ l < 63 ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
    let x := (D.atSite i).total b
    let y := (D.atSite j).total b
    let z := (D.atSite k).total b
    let t := (D.atSite l).total b
    ⟨(mark k l ||| 2 ^ j) ||| 2 ^ i, 0,
      triangle b p (x * y + z * t) (x * z + y * t) (x * t + y * z)⟩
  else blank

lemma four_ok (i j k l p : ℕ) : Good b M D 2 (four b D i j k l p) := by
  unfold four
  split
  next h =>
    obtain ⟨hi, hj, hk, hl, a, c, d, e, f, g⟩ := h
    have x := (D.atSite i).total_ok b M
    have y := (D.atSite j).total_ok b M
    have z := (D.atSite k).total_ok b M
    have t := (D.atSite l).total_ok b M
    intro _
    refine ⟨_, triangle_ok b M p ((x.mul y).add (z.mul t)) ((x.mul z).add (y.mul t))
      ((x.mul t).add (y.mul z)), Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [append hi, append hj, marked hk hl]
    exact Parity.four M.V (board M D) a c d e f g
  · exact Good.blank

end Shannon.Axial.Masks

/-!
## Joining disjoint sets of positions

Two or three auxiliary positions interleave the two products in the
even arm. Their supporting contacts account for the additional cost.
The test for disjointness is on occurrences, so two copies of the same
factor can appear on opposite sides of the partition.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

def wide (b : Book) (s t : Record) (i j k l m n o p q r : ℕ) : Entry :=
  if ready s ∧ ready t ∧ s.x.level = 0 ∧ t.x.level = 0 ∧ s.x.bits &&& t.x.bits = 0 then
    let a := s.y.price
    let d := t.y.price
    let u := ratio b i
    let v := ratio b j
    let z := d * X b k
    let e := d * Y b k
    let h := line b m (line b l (u * v) u) v
    let f := line b n (u * v * (a + z)) (v * a + a * d + u * z)
    let g := line b o f (u * a + z * IY b j)
    let w := line b q (line b p g (a + e * h)) e
    ⟨s.x.bits ||| t.x.bits, 0, Y b i * Y b j * line b r (s.x.price * t.x.price * h) w⟩
  else blank

lemma Safe.wide {b : Book} {M : Market} {D : Table} {s t : Record}
    (hs : Safe b M D s) (ht : Safe b M D t) (i j k l m n o p q r : ℕ) :
    Good b M D 2 (Masks.wide b s t i j k l m n o p q r) := by
  unfold Masks.wide
  split
  next h =>
    obtain ⟨rs, rt, es, et, disj⟩ := h
    obtain ⟨x, a, hx, ha, X, A⟩ := hs.read rs
    obtain ⟨y, d, hy, hd, Y, B⟩ := ht.read rt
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
    refine ⟨_, paid, Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [join, ← Parity.Triple.normalized _ _ _ hx.pos hy.pos hd.pos]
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
    let f := line b k (a * d + v * z) (z + v * d)
    let w := line b m (line b l f (d + v * q)) q
    ⟨s.x.bits ||| t.x.bits, 0, Y b j * line b n (v * (s.x.price * t.x.price)) w⟩
  else blank

lemma Safe.double {b : Book} {M : Market} {D : Table} {s t : Record}
    (hs : Safe b M D s) (ht : Safe b M D t) (i j k l m n : ℕ) :
    Good b M D 2 (Masks.double b s t i j k l m n) := by
  unfold Masks.double
  split
  next h =>
    obtain ⟨rs, rt, es, et, disj⟩ := h
    obtain ⟨x, a, hx, ha, X, A⟩ := hs.read rs
    obtain ⟨y, d, hy, hd, Y, B⟩ := ht.read rt
    have v := M.vratio b j
    have q := ha.mul (M.y b i)
    have z := ha.mul (M.x b i)
    have f := line_ok b M k ((ha.mul hd).add (v.mul z)) (z.add (v.mul hd))
    have w := line_ok b M m (line_ok b M l f (hd.add (v.mul q))) q
    intro _
    refine ⟨_, (M.y b j).mul (line_ok b M n (v.mul (hx.mul hy)) w), Parity.Claim.start (small _) ?_⟩
    dsimp only
    rw [join]
    exact Parity.Triple.pair_price (separate disj) (M.t i) (M.t j)
      (X.base es) (A.base es) (Y.base et) (B.base et)
  · exact Good.blank

end Shannon.Axial.Masks
