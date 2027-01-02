module

public import Shannon.Supports

@[expose] public section

/-!
# Reading a divided column

The physical angle has two lifts for a given second reading z.
The requirements below depend only on the two ways in which this
column can interact with ordinary columns. They do not specify how
to exclude an earlier middle *within* the column.
-/

namespace Shannon.Row
noncomputable section
open Set Shannon.Tree

def twice (z : ℝ) := 2*z-2
def flip (r : ℝ) := 2-2*r
def height (v τ : ℝ) := 2-2*v+τ

namespace Law
variable (p : Law) (H : Family)

def Q (r τ z : ℝ) := p.E - 13/12 + p.B*r - 2*p.D + (z-τ)/2
def R (r τ z : ℝ) := p.Δ + 1 - 2*p.Q r τ z
def edge (τ : ℝ) := 1-4*p.E+2*τ

def back (r : ℝ) (U : Tree) := branch true (p.move r U)

def resume (r s : ℝ) (U : Tree) := p.move s (p.back r U)

def shows (r τ j z : ℝ) (U : Tree) :=
  head (p.move r U) = angle (p.Q r τ z + j)

def negTest (r τ z : ℝ) (P : Tree) :=
  (-4 : ℤ) • P ∈ H (p.rebate (flip r) (τ-z))

def posTest (r τ z : ℝ) (P : Tree) :=
  (2 : ℕ) • P ∈ H (p.rebate r ((twice z-p.edge τ)/4))

lemma back_eq (r : ℝ) (U : Tree) :
    p.back r U = branch true U + p.shear (p.k*r) := by
  rw [back,move,map_add,shear_right]

lemma resume_eq (r s : ℝ) (U : Tree) :
    p.resume r s U = branch true U + p.shear (p.k*r+s) := by
  rw [resume,move,back_eq,add_assoc,map_add]

lemma charge_left (r : ℝ) (U : Tree) : branch false (p.move r U) = branch false U := by
  rw [move,map_add,shear_left,add_zero]

variable {p} {r τ j z : ℝ} {U : Tree}

lemma shows.middle (a : p.shows r τ j z U) (hj : j=0 ∨ j=1) :
    head (p.move (flip r) ((-2:ℤ) • U)) = angle (p.R r τ z) := by
  unfold shows move at a
  rw [map_add,shear_head] at a
  rw [move,map_add,map_zsmul,shear_head,show head U =
    angle (p.Q r τ z + j) - angle (p.lam*r) from eq_sub_of_add_eq a,
    ← map_sub,← map_zsmul,←map_add,zsmul_eq_mul]
  push_cast
  have eq : -2*(p.Q r τ z+j-p.lam*r)+p.lam*flip r = p.R r τ z-2*j := by
    unfold R lam flip
    ring
  rw [eq]
  rcases hj with rfl|rfl
  · rw [mul_zero,sub_zero]
  · rw [mul_one,map_sub,angle_two,sub_zero]

end Law
end
end Shannon.Row
