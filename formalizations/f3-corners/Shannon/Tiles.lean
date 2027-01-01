module

public import Shannon.Circle

@[expose] public section

/-!
# A triangular grid for the first labels

A point of the phase torus has three coordinates modulo one summing to
zero. In the plane of lifts with sum zero and diameter less than one,
permutation and negation give twelve copies of a fundamental triangle.
We use nine small triangles in it, in three groups of three. Each small
triangle is given in the orientation used in its group.

The two edge vectors have determinant ±6 in units of 1/18. Six offsets
supply the six lattice cosets. Only disjointness of the interiors is
needed. The small gaps left at the boundaries disappear in the limit.
-/

namespace Shannon.TernaryCorner
namespace Tiles
open Finset

abbrev Patch := J × J
abbrev Spin := Bool × J × Bool
abbrev Tile := Patch × Spin

/-- Permute the observers. The first bit of a spin independently
reverses the signs. -/
def spin (s : Spin) : Equiv.Perm J :=
  (if s.2.2 then Equiv.neg J else Equiv.refl J).trans (Equiv.addLeft s.2.1)

def sign (s : Spin) (z : ℤ) := if s.1 then -z else z

/-- Rows are vertices. Columns are the three axes. -/
def vertices : J → J → J → J → ℤ :=
  ![
    ![![![0, 0, 0], ![-3, 0, 3], ![-4, 2, 2]],
      ![![-2, 7, -5], ![-4, 8, -4], ![-4, 11, -7]],
      ![![6, 0, -6], ![3, 0, -3], ![5, 2, -7]]],
    ![![![-7, 2, 5], ![-3, 0, 3], ![-4, 2, 2]],
      ![![2, -7, 5], ![4, -8, 4], ![2, -4, 2]],
      ![![-7, 11, -4], ![-4, 8, -4], ![-6, 12, -6]]],
    ![![![-10, 2, 8], ![-6, 0, 6], ![-7, 2, 5]],
      ![![7, -5, -2], ![10, -8, -2], ![11, -7, -4]],
      ![![0, -9, 9], ![2, -10, 8], ![0, -6, 6]]]]

/-- Corrections to the last two barycentric coordinates in sixths. -/
def shifts : J → J → Fin 6 → ℤ × ℤ :=
  ![
    ![![(0, 0), (0, 3), (2, 0), (2, 3), (4, 0), (4, 3)],
      ![(0, 0), (0, 3), (2, 1), (2, 4), (4, 2), (4, 5)],
      ![(0, 0), (1, 3), (2, 0), (3, 3), (4, 0), (5, 3)]],
    ![![(0, 0), (0, 2), (0, 4), (3, 0), (3, 2), (3, 4)],
      ![(0, 0), (0, 2), (0, 4), (3, 1), (3, 3), (3, 5)],
      ![(0, 0), (1, 3), (2, 0), (3, 3), (4, 0), (5, 3)]],
    ![![(0, 0), (0, 2), (0, 4), (3, 0), (3, 2), (3, 4)],
      ![(0, 0), (0, 3), (2, 0), (2, 3), (4, 0), (4, 3)],
      ![(0, 0), (0, 2), (0, 4), (3, 1), (3, 3), (3, 5)]]]

def vert (p : Patch) := vertices p.1 p.2

def axis (t : Tile) (j i : J) := sign t.2 (vert t.1 i (spin t.2 j))

def dot {R : Type} [Semiring R] (a b : J → R) := a 0*b 0 + a 1*b 1 + a 2*b 2

def offset (p : Patch) (c : Fin 6) : J → ℤ :=
  let a := shifts p.1 p.2 c
  ![24 - a.1 - a.2, 24 + a.1, 24 + a.2]

def top (a : J → ℤ) := max (a 0) (max (a 1) (a 2))
def bot (a : J → ℤ) := min (a 0) (min (a 1) (a 2))

def form (t : Tile) (k : J × Bool) (i : J) :=
  if k.2 then axis t k.1 i - axis t (k.1+1) i else axis t k.1 i

def det (t : Tile) :=
  let a := axis t 0
  let b := axis t 1
  (a 0 - a 2)*(b 1 - b 2) - (a 1 - a 2)*(b 0 - b 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem separate_faces : ∀ t u : Tile, t ≠ u → ∃ k : J × Bool,
    top (form t k) ≤ bot (form u k) ∨ top (form u k) ≤ bot (form t k) := by
  decide +kernel

theorem nonsingular : ∀ t, det t ≠ 0 := by decide +kernel
theorem zero_axes : ∀ t i, axis t 0 i + axis t 1 i + axis t 2 i = 0 := by decide +kernel
theorem width : ∀ t i j k, axis t i k - axis t j k ≤ 18 := by decide +kernel
theorem inside : ∀ t i j, ∃ k, axis t i k - axis t j k < 18 := by decide +kernel
theorem varying : ∀ t k, bot (form t k) < top (form t k) := by decide +kernel
theorem offsum : ∀ p c, offset p c 0 + offset p c 1 + offset p c 2 = 72 := by
  decide +kernel
theorem offpos : ∀ p c i, 12 ≤ offset p c i ∧ offset p c i ≤ 30 := by decide +kernel
theorem offinj : ∀ p c d, (offset p c 1 - offset p d 1) % 6 = 0 →
    (offset p c 2 - offset p d 2) % 6 = 0 → c = d := by decide +kernel
theorem divides : ∀ t c j, dot (axis t j) (offset t.1 c) % 6 = 0 := by decide +kernel
theorem small : ∀ t j i, -12 ≤ axis t j i ∧ axis t j i ≤ 12 := by decide +kernel

def negative (p : Patch) (j : J) := decide (top (fun i => vert p i j) ≤ 0)
def isNeg (t : Tile) (j : J) := xor t.2.1 (negative t.1 (spin t.2 j))

theorem signs : ∀ t j, if isNeg t j then top (axis t j) ≤ 0 ∧ bot (axis t j) ≤ -2
    else 0 ≤ bot (axis t j) ∧ 2 ≤ top (axis t j) := by decide +kernel

end Tiles
end Shannon.TernaryCorner
