module

public import Shannon.SliceRows
public import Shannon.ContactRows

@[expose] public section

/-!
# Projected sections on a line and a square

On a square, group the factors by the difference of their letters.
The two off-diagonal fibers have equal price and use the same section.
-/

namespace Shannon.Axial.Slice
open Tensor Target Tangent

structure Rule where
  i : ℕ
  j : ℕ
  l : ℕ
  r : ℕ
  rounds : List Axes.Round

variable (b : Book)

def applyRule (s : Rule) (m c : Price) := sectionPrice b s.i s.j s.l s.r s.rounds m c

def input (i : ℕ) := TB b i * IA b i

def single (i : ℕ) (r : Rule) :=
  applyRule b r (half (N 1+N 1)) (input b i) * TA b i

def pair (i j : ℕ) (r : Rule) (l m : ℕ) :=
  let x := input b i
  let y := input b j
  triple b m (applyRule b r (half (x+y)) (N 1)) (triple b l (N 1) (x*y)) * (TA b i * TA b j)

variable (M : Market)

private lemma input_ok (i : ℕ) :
    M.Valid b (input b i) ((M.tr i).b*(M.tr i).a⁻¹) :=
  (M.trB b i).mul (M.ia b i)

theorem single_ok (i : ℕ) (r : Rule) : M.Valid b (single b i r) 1 := by
  have t := half_ok b M ((M.one b).add (M.one b))
  rw [show ((1:ℝ)+1)/2 = 1 by norm_num] at t
  have h := section_ok b M r.i r.j r.l r.r r.rounds t (input_ok b M i)
  rw [Basis.unit M] at h
  apply (h.mul (M.trA b i)).mono
  exact (inv_mul_cancel₀ (M.tr i).ap.ne').le

theorem pair_ok (i j : ℕ) (r : Rule) (l m : ℕ) : M.Valid b (pair b i j r l m) 1 := by
  have x := input_ok b M i
  have y := input_ok b M j
  have p := LocalRow.projection M zero_lt_one x.pos zero_lt_one y.pos
  dsimp only at p
  simp only [one_mul,mul_one] at p
  rw [add_comm ((M.tr j).b*_)] at p
  have w := section_ok b M r.i r.j r.l r.r r.rounds (half_ok b M (x.add y)) (M.one b)
  have h := (triple_ok b M m w (triple_ok b M l (M.one b) (x.mul y))).mono p
  rw [Basis.unit M, Basis.unit M] at h
  apply (h.mul ((M.trA b i).mul (M.trA b j))).mono
  have hi := (M.tr i).ap
  have hj := (M.tr j).ap
  exact le_of_eq (by field_simp)

end Shannon.Axial.Slice
