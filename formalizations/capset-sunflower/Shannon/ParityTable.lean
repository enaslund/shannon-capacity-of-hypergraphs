module

public import Shannon.LinePrice
public import Shannon.ParityBlock

@[expose] public section

/-!
# Data and prices for a parity comparison

A site is specified by a contact or by the unweighted ternary line.
The absent letter has weight one, so the inverse cost of each position
is read off from the normalized contact. A block is specified by two
positive integers giving the ratio of its discount to its complement.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

inductive Factor where
  | bit (i : ℕ)
  | unit
  | trit (i : ℕ)

structure Table where
  sites : List Factor
  keep : ℕ
  lose : ℕ

variable (b : Book) (M : Market) (D : Table)

def Table.atSite (i : ℕ) := D.sites[i]?.getD Factor.unit

noncomputable def Factor.site : Factor → Parity.Site
  | .bit i => ⟨false, (M.t i).v, (M.t i).vp⟩
  | .unit => ⟨true, 1, one_pos⟩
  | .trit i => ⟨true, (M.tr i).ordinary, (M.tr i).ordinary_pos⟩

noncomputable def board : Parity.Board := fun i => (D.atSite i).site M

def Factor.isTrit : Factor → Bool
  | .bit _ => false
  | _ => true

def Factor.weight : Factor → Price
  | .bit i => ratio b i
  | .unit => N 1
  | .trit i => TA b i * IB b i

def Factor.total (f : Factor) := if f.isTrit then N 2 * f.weight b else f.weight b

def Factor.discount : Factor → Price
  | .bit i => Y b i
  | .unit => b.inverse 3
  | .trit i => TB b i

lemma Factor.flag (f : Factor) : (f.site M).trit = f.isTrit := by cases f <;> rfl

lemma Factor.weight_ok (f : Factor) : M.Valid b (f.weight b) (f.site M).weight := by
  cases f with
  | bit i => exact M.vratio b i
  | unit => exact M.one b
  | trit i =>
    have h := (M.trA b i).mul (M.ib b i)
    rw [← div_eq_mul_inv] at h
    exact h

lemma Factor.total_ok (f : Factor) : M.Valid b (f.total b) (f.site M).total := by
  rw [Factor.total, Parity.Site.total, f.flag]
  split
  · exact (M.two b).mul (f.weight_ok b M)
  · exact f.weight_ok b M

lemma Factor.cost_ok (f : Factor) : M.Valid b (f.discount b) ((f.site M).fee M.V)⁻¹ := by
  cases f with
  | bit i =>
    change M.Valid b _ (S M.V (M.t i).v 1)⁻¹
    rw [Contact.value, one_div, inv_inv]
    exact M.y b i
  | unit =>
    change M.Valid b _ (K M.V 1 1 1)⁻¹
    rw [K_unit]
    exact M.gammaInv b
  | trit i =>
    change M.Valid b _ (K M.V (M.tr i).ordinary (M.tr i).ordinary 1)⁻¹
    rw [TritContact.bill, one_div, inv_inv]
    exact M.trB b i

/-- The bits identify the actual occurrences, even for repeated factors. -/
def decode (m n : ℕ) : Parity.Mask := (Finset.range n).filter (m.testBit ·)

abbrev sites (m : ℕ) := decode m 63

lemma mem {m i : ℕ} : i ∈ sites m ↔ i < 63 ∧ m.testBit i := by
  simp [sites, decode]

lemma small (m : ℕ) : ∀ i ∈ sites m, i < 63 := fun _ h => (mem.mp h).1

lemma append {i : ℕ} (hi : i < 63) (m : ℕ) :
    sites (m ||| 2 ^ i) = insert i (sites m) := by
  ext j
  rw [mem, Finset.mem_insert, mem, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases e : i = j
  · subst j
    simp [hi]
  · simp [e, Ne.symm e]

lemma join (m n : ℕ) : sites (m ||| n) = sites m ∪ sites n := by
  ext i
  simp only [Finset.mem_union, mem, Nat.testBit_or, Bool.or_eq_true, and_or_left]

lemma separate {m n : ℕ} (h : m &&& n = 0) : Disjoint (sites m) (sites n) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have e := congrArg (fun r : ℕ => r.testBit i) h
  simp [(mem.mp hi).2, (mem.mp hj).2] at e

def discount (m : ℕ) : ℕ → Price
  | 0 => N 1
  | n + 1 => if m.testBit n then (D.atSite n).discount b * discount m n else discount m n

lemma discount_ok (m n : ℕ) :
    M.Valid b (discount b D m n) (Parity.bill M.V (board M D) (decode m n))⁻¹ := by
  unfold Parity.bill decode
  induction n with
  | zero => simpa [discount] using M.one b
  | succ n ih =>
    rw [discount, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.prod_insert (by simp), mul_inv]
      exact ((D.atSite n).cost_ok b M).mul ih
    · exact ih

def Table.u := D.keep + 1
def Table.v := D.u + (D.lose + 1)
def Table.price := Price.fixed D.u D.v

lemma Table.bounds : 0 < D.u ∧ D.u < D.v := by unfold Table.v Table.u; omega

noncomputable def Table.block : Parity.Block where
  q := (D.u : ℝ) / D.v
  pos := div_pos (by exact_mod_cast D.bounds.1)
    (by exact_mod_cast D.bounds.1.trans D.bounds.2)
  lt := (div_lt_one (by exact_mod_cast D.bounds.1.trans D.bounds.2 : (0 : ℝ) < D.v)).mpr
    (by exact_mod_cast D.bounds.2)

lemma center_ok (n : ℕ) : M.Valid b (D.price ^ n) (D.block.q ^ n) :=
  (M.fixed b D.bounds.1 (D.bounds.1.trans D.bounds.2)).pow n

end Shannon.Axial.Masks

/-!
## Moving through a block of ordered sites

For a block of discount q, the coefficients are (1+q²)/2, (1−q²)/2
and (1−q)²/2. They are computed as positive rational numbers before
rounding. A jump of k + 1 blocks uses the same formulas with q raised
to the power k + 1.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (M : Market) (D : Table)

/-- A jump with code k traverses k+1 blocks. -/
def Table.num (k : ℕ) := D.u ^ (k + 1)
def Table.den (k : ℕ) := D.v ^ (k + 1)

lemma Table.boundsN (k : ℕ) : 0 < D.num k ∧ D.num k < D.den k :=
  ⟨pow_pos D.bounds.1 _, Nat.pow_lt_pow_left D.bounds.2 (Nat.succ_ne_zero k)⟩

lemma Table.ratio_eq (k : ℕ) : D.block.q ^ (k + 1) = (D.num k : ℝ) / D.den k := by
  simp only [block, num, den, div_pow, Nat.cast_pow]

def Table.stay (k : ℕ) := Price.fixed ((D.den k) ^ 2 + (D.num k) ^ 2) (2 * (D.den k) ^ 2)
def Table.cross (k : ℕ) := Price.fixed ((D.den k) ^ 2 - (D.num k) ^ 2) (2 * (D.den k) ^ 2)
def Table.extra (k : ℕ) := Price.fixed (((D.den k) - (D.num k)) ^ 2) (2 * (D.den k) ^ 2)

lemma stay_ok (k : ℕ) : M.Valid b (D.stay k) ((1 + (D.block.q ^ (k + 1)) ^ 2) / 2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have e := M.fixed b (by positivity : 0 < (D.den k) ^ 2 + (D.num k) ^ 2)
    (by positivity : 0 < 2 * (D.den k) ^ 2)
  apply e.mono
  apply le_of_eq
  push_cast
  rw [D.ratio_eq]
  field_simp

lemma cross_ok (k : ℕ) : M.Valid b (D.cross k) ((1 - (D.block.q ^ (k + 1)) ^ 2) / 2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have g := Nat.pow_lt_pow_left (D.boundsN k).2 (by decide : 2 ≠ 0)
  have e := M.fixed b (Nat.sub_pos_of_lt g) (by positivity : 0 < 2 * (D.den k) ^ 2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_sub g.le]
  push_cast
  rw [D.ratio_eq]
  field_simp

lemma extra_ok (k : ℕ) : M.Valid b (D.extra k) ((1 - (D.block.q ^ (k + 1))) ^ 2 / 2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have e := M.fixed b (pow_pos (Nat.sub_pos_of_lt (D.boundsN k).2) 2)
    (by positivity : 0 < 2 * (D.den k) ^ 2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_pow, Nat.cast_sub (D.boundsN k).2.le]
  push_cast
  rw [D.ratio_eq]
  field_simp

def moveX (k n : ℕ) (a c : Price) :=
  D.stay k * a + D.cross k * (c + D.price ^ n * b.direct 5)

def moveY (k n : ℕ) (a c : Price) :=
  D.cross k * a + D.stay k * c + D.extra k * (D.price ^ n * b.direct 5)

variable {a c : Price} {x y : ℝ}

lemma moveX_ok (k n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveX b D k n a c) (Parity.nextX M.V (D.block.q ^ (k + 1)) (D.block.q ^ n) x y) :=
  ((stay_ok b M D k).mul hx).add
    ((cross_ok b M D k).mul (hy.add ((center_ok b M D n).mul (M.width b))))

lemma moveY_ok (k n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveY b D k n a c) (Parity.nextY M.V (D.block.q ^ (k + 1)) (D.block.q ^ n) x y) :=
  (((cross_ok b M D k).mul hx).add ((stay_ok b M D k).mul hy)).add
    ((extra_ok b M D k).mul ((center_ok b M D n).mul (M.width b)))

end Shannon.Axial.Masks

/-!
## Checking the recursion on parity classes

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

def blank : Entry := ⟨0, 0, N 1⟩
def empty : Record := ⟨blank, blank⟩

variable {b : Book} {M : Market} {D : Table} {r : Record}

def Good (b : Book) (M : Market) (D : Table) (k : Parity.Digit) (e : Entry) :=
  e.bits ≠ 0 → ∃ x, M.Valid b e.price x ∧
    Parity.Claim M.V (board M D) 63 D.block (sites e.bits) k e.level x

def Safe (b : Book) (M : Market) (D : Table) (r : Record) :=
  Good b M D 1 r.x ∧ Good b M D 2 r.y

lemma Good.blank {k : Parity.Digit} : Good b M D k Masks.blank := by simp [Good, Masks.blank]
lemma Safe.empty : Safe b M D Masks.empty := ⟨Good.blank, Good.blank⟩

def ready (r : Record) :=
  r.x.bits != 0 && r.x.bits == r.y.bits && r.x.level == r.y.level

lemma Safe.read (h : Safe b M D r) (e : ready r) :
    ∃ x y, M.Valid b r.x.price x ∧ M.Valid b r.y.price y ∧
      Parity.Claim M.V (board M D) 63 D.block (sites r.x.bits) 1 r.x.level x ∧
      Parity.Claim M.V (board M D) 63 D.block (sites r.x.bits) 2 r.x.level y := by
  simp only [ready, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
  obtain ⟨⟨ne, t⟩, s⟩ := e
  obtain ⟨x, hx, X⟩ := h.1 ne
  obtain ⟨y, hy, Y⟩ := h.2 (t ▸ ne)
  rw [← t, ← s] at Y
  exact ⟨x, y, hx, hy, X, Y⟩

variable (b D)

inductive Side where
  | odd
  | even

def Side.digit : Side → Parity.Digit
  | .odd => 1
  | .even => 2

/-- To extend a parity class we need both prices on the same sites and
at the same level. Indices below 63 add a fresh site. Index 63 advances
through a block of small ordered positions. -/
def extend (side : Side) (r : Record) (j k : ℕ) : Entry :=
  if ready r then
    if j < 63 then
      if r.x.bits.testBit j then blank else
        let f := D.atSite j
        let price := match side with
          | .odd => line b k (f.total b * r.y.price) (r.x.price + f.total b * D.price ^ r.x.level)
          | .even => if f.isTrit then triple b k (f.weight b * r.x.price) r.y.price
            else line b k (f.total b * r.x.price) r.y.price
        ⟨r.x.bits ||| 2 ^ j, r.x.level, price⟩
    else
      let move := match side with
        | .odd => moveX
        | .even => moveY
      ⟨r.x.bits, r.x.level + (k + 1), move b D k r.x.level r.x.price r.y.price⟩
  else blank

variable {b D}

lemma Safe.extend (h : Safe b M D r) (side : Side) (j k : ℕ) :
    Good b M D side.digit (Masks.extend b D side r j k) := by
  unfold Masks.extend
  split
  next e =>
    obtain ⟨x, y, hx, hy, X, Y⟩ := h.read e
    split
    next hw =>
      split
      · exact Good.blank
      next ht =>
        have hj : j ∉ sites r.x.bits := fun t => ht (mem.mp t).2
        have d := (D.atSite j).total_ok b M
        intro _
        dsimp only
        rw [append hw]
        cases side with
        | odd => exact ⟨_, line_ok b M k (d.mul hy) (hx.add (d.mul (center_ok b M D _))),
            Parity.Claim.odd hj hw X Y⟩
        | even =>
          dsimp only
          split
          next flag =>
            have tr : (board M D j).trit := ((D.atSite j).flag M).trans flag
            exact ⟨_, triple_ok b M k (((D.atSite j).weight_ok b M).mul hx) hy,
              Parity.Claim.trit hj hw tr X Y⟩
          · exact ⟨_, line_ok b M k (d.mul hx) hy, Parity.Claim.even hj hw X Y⟩
    · intro _
      cases side with
      | odd => exact ⟨_, moveX_ok b M D k _ hx hy, (X.blocks Y _).1⟩
      | even => exact ⟨_, moveY_ok b M D k _ hx hy, (X.blocks Y _).2⟩
  · exact Good.blank

end Shannon.Axial.Masks
