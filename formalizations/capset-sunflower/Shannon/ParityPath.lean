module

public import Shannon.ParityTable
public import Shannon.ParityHole

@[expose] public section

/-!
# Checking a path to the omitted word

At every pivot look up both unmodified prices in the table of parity
comparisons. Only one extra price needs to be carried. A marked pivot
creates the first deletion or turns an odd deletion into an even one.
An invalid path yields a blank entry.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

structure Path where
  even : Bool
  entry : Entry

def Path.blank : Path := ⟨false, Masks.blank⟩

variable {b : Book} {M : Market} {D : Table} {s : Path} {r : Record}

def Path.Safe (b : Book) (M : Market) (D : Table) (s : Path) :=
  s.entry.bits ≠ 0 → ∃ L d, M.Valid b s.entry.price d ∧
    Parity.Hole M.V (board M D) 63 D.block (sites s.entry.bits)
      L (Parity.Hole.side s.even) s.entry.level d

lemma Path.safe_blank : Path.Safe b M D Path.blank := by simp [Path.Safe, Path.blank, Masks.blank]

variable (b D)

def Path.flow (s : Path) (r : Record) (k : ℕ) :=
  let u := r.y.price + D.price ^ r.x.level * b.direct 5
  D.price ^ (k + 1) * s.entry.price +
    if s.even then D.cross k * r.x.price + D.extra k * u else D.extra k * r.x.price + D.cross k * u

def Path.readyAt (s : Path) (r : Record) :=
  s.entry.bits == r.x.bits && s.entry.level == r.x.level

def Path.unit : Factor → Bool
  | .unit => true
  | _ => false

def Path.advance (s : Path) (r : Record) (j k : ℕ) (mark : Bool) : Path :=
  if ready r then
    if j < 63 ∧ r.x.bits.testBit j = false then
      let f := D.atSite j
      let d := f.total b
      let m := r.x.bits ||| 2 ^ j
      let n := r.x.level
      if mark && unit f then
        if s.readyAt r && !s.even then
          ⟨true, ⟨m, n, triple b k (half (s.entry.price + r.x.price)) r.y.price⟩⟩
        else ⟨false, ⟨m, n, line b k (d * r.y.price) (r.x.price + f.weight b * D.price ^ n)⟩⟩
      else if s.readyAt r then
        if s.even then
          ⟨true, ⟨m, n, if f.isTrit then triple b k (f.weight b * r.x.price) s.entry.price
            else line b k (d * r.x.price) s.entry.price⟩⟩
        else ⟨false, ⟨m, n, line b k (d * r.y.price) (s.entry.price + d * D.price ^ n)⟩⟩
      else blank
    else if s.readyAt r then ⟨s.even, ⟨r.x.bits, r.x.level + (k + 1), s.flow b D r k⟩⟩ else blank
  else blank

variable {b D}

lemma Path.Safe.read (g : s.Safe b M D) (e : ready r) (f : s.readyAt r) :
    ∃ L d, M.Valid b s.entry.price d ∧
    Parity.Hole M.V (board M D) 63 D.block (sites r.x.bits)
      L (Parity.Hole.side s.even) r.x.level d := by
  simp only [ready, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
  simp only [Path.readyAt, Bool.and_eq_true, beq_iff_eq] at f
  rw [← f.1, ← f.2]
  exact g (f.1.trans_ne e.1.1)

private lemma Path.unit_ok {j : ℕ} (e : Path.unit (D.atSite j)) (M : Market) :
    (board M D j).trit ∧ (board M D j).weight = 1 := by
  unfold board
  cases h : D.atSite j <;> rw [h] at e <;> first | contradiction | exact ⟨rfl, rfl⟩

private lemma Path.flow_ok (k : ℕ) {x y d : ℝ} (hx : M.Valid b r.x.price x)
    (hy : M.Valid b r.y.price y) (hd : M.Valid b s.entry.price d) :
    M.Valid b (s.flow b D r k)
      (Parity.Hole.next M.V (D.block.q ^ (k + 1)) s.even (D.block.q ^ r.x.level) x y d) := by
  have t := hy.add ((center_ok b M D r.x.level).mul (M.width b))
  have v := (center_ok b M D (k + 1)).mul hd
  unfold flow Parity.Hole.next
  dsimp only
  split
  · exact v.add (((cross_ok b M D k).mul hx).add ((extra_ok b M D k).mul t))
  · exact v.add (((extra_ok b M D k).mul hx).add ((cross_ok b M D k).mul t))

theorem Path.Safe.advance (g : s.Safe b M D) (h : Masks.Safe b M D r) (j k : ℕ) (a : Bool) :
    (s.advance b D r j k a).Safe b M D := by
  unfold Path.advance
  split
  next e =>
    obtain ⟨x, y, hx, hy, X, Y⟩ := h.read e
    split
    next w =>
      have hj : j ∉ sites r.x.bits := fun t => Bool.false_ne_true (w.2.symm.trans (mem.mp t).2)
      have z := (D.atSite j).total_ok b M
      have v := (D.atSite j).weight_ok b M
      dsimp only
      split
      next u =>
        simp only [Bool.and_eq_true] at u
        obtain ⟨ht, hu⟩ := unit_ok u.2 M
        split
        next f =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at f
          obtain ⟨L, d, hd, Z⟩ := g.read e f.1
          rw [f.2] at Z
          intro _
          refine ⟨insert j L, _, triple_ok b M k (half_ok b M (hd.add hx)) hy, ?_⟩
          dsimp only
          rw [append w.1]
          exact Parity.Hole.second hj w.1 ht hu Z X Y
        · intro _
          refine ⟨{j}, _, line_ok b M k (z.mul hy) (hx.add (v.mul (center_ok b M D _))), ?_⟩
          dsimp only
          rw [append w.1]
          exact Parity.Hole.first hj w.1 ht hu X Y
      split
      next f =>
        obtain ⟨L, d, hd, Z⟩ := g.read e f
        split
        next m =>
          rw [m] at Z
          intro _
          split
          next flag =>
            have ht : (board M D j).trit := ((D.atSite j).flag M).trans flag
            refine ⟨L, _, triple_ok b M k (v.mul hx) hd, ?_⟩
            dsimp only
            rw [append w.1]
            exact Parity.Hole.trit hj w.1 ht X Z
          · refine ⟨L, _, line_ok b M k (z.mul hx) hd, ?_⟩
            dsimp only
            rw [append w.1]
            exact Parity.Hole.even hj w.1 X Z
        next m =>
          rw [Bool.eq_false_iff.mpr m] at Z
          intro _
          refine ⟨L, _, line_ok b M k (z.mul hy) (hd.add (z.mul (center_ok b M D _))), ?_⟩
          dsimp only
          rw [append w.1]
          exact Parity.Hole.odd hj w.1 Z Y
      · exact safe_blank
    · split
      next f =>
        obtain ⟨L, d, hd, Z⟩ := g.read e f
        exact fun _ => ⟨L, _, flow_ok k hx hy hd, Parity.Hole.blocks s.even X Y Z _⟩
      · exact safe_blank
  · exact safe_blank

end Shannon.Axial.Masks
