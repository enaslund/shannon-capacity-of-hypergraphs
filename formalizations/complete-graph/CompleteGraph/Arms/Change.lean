module

public import CompleteGraph.Arms.Blocks

@[expose] public section

/-!
# The paired change of basis, in blocks

E reads the two anchor positions. J interpolates on the two pivots.
The residual product (I-JC)(I-BE) needs just the remaining m positions.
Keeping the interpolation explicit avoids division by 2.
-/

noncomputable section
namespace Shannon.Complete.Arms

variable {m : ℕ} {M : Type} [Ring M]
variable (G : Affine m → M)

abbrev Square (m : ℕ) (M : Type) := Matrix (Letter m) (Letter m) M

def E (m : ℕ) (M : Type) [Ring M] : Matrix Bool (Letter m) M :=
  Matrix.of fun i y => (1 : Square m M) (anchor m i) y

def slope (x : Letter m) : M :=
  ((1 : Square m M) x (some (pivot m false)) -
   (1 : Square m M) x (some (pivot m true))) * (G (pivot m false) - G (pivot m true))

def J : Matrix (Letter m) Bool M :=
  Matrix.of fun x i => if i then slope G x else
    (1 : Square m M) x (some (pivot m true)) - slope G x * G (pivot m true)

def W : Square m M := 1 - J G * C G
def V : Square m M := 1 - B G * E m M

/-- Interleave two pairs of distinguished positions and the m residual slots. -/
def slots {T : Type} (a b : Bool → T) (r : Letter m → T) : Letter m → T
  | none => a true
  | some none => a false
  | some (some none) => b false
  | some (some (some i)) => Fin.cases (b true) (fun j => r (some (some (some j.succ)))) i

def P : Square m M :=
  Matrix.of fun x => slots (B G x) (J G x) (W G x)

def Q : Square m M :=
  Matrix.of fun j y => slots (fun i => E m M i y) (fun i => C G i y)
    (fun k => V G k y) j

theorem P_anchor (x : Letter m) (i : Bool) : P G x (anchor m i) = B G x i := by
  cases i <;> rfl

theorem Q_pivot (y : Letter m) (i : Bool) : Q G (some (pivot m i)) y = C G i y := by
  cases i <;> rfl

namespace Frame
variable {G} (h : Frame G)
include h

lemma vanishing_left (x : Letter m) (i : Bool) : W G x (some (pivot m i)) = 0 := by
  have d := h.dist (pivot m false) (pivot m true) (by simp [pivot])
  rw [W,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_bool]
  simp only [C,Matrix.of_apply,col,mul_one,J,ite_true,Bool.false_eq_true,ite_false]
  cases i
  · rw [add_sub_left_comm,← mul_sub,slope,mul_assoc,d,mul_one]
    abel
  · abel

lemma vanishing_right (y : Letter m) (i : Bool) : V G (anchor m i) y = 0 := by
  cases i <;> simp [V,Matrix.mul_apply,B,E,anchor,col,h.zero] <;> exact sub_self _

lemma partition :
    B G * E m M + J G * C G + W G * V G = 1 := by
  unfold W V
  rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,← Matrix.mul_assoc (J G * C G),
    Matrix.mul_assoc (J G) (C G) (B G),h.CB,Matrix.mul_zero,Matrix.zero_mul]
  abel

theorem PQ : P G * Q G = 1 := by
  refine Eq.trans ?_ h.partition
  ext x y
  have w₀ := h.vanishing_left x false
  have w₁ := h.vanishing_left x true
  have v₀ := h.vanishing_right y false
  have v₁ := h.vanishing_right y true
  simp only [anchor,pivot] at w₀ w₁ v₀ v₁
  simp only [P,Q,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,Fintype.sum_option,
    Fintype.sum_bool,Fin.sum_univ_succ,slots,Fin.cases_zero,Fin.cases_succ,
    w₀,w₁,v₀,v₁,mul_zero,zero_mul]
  abel

end Frame
end Shannon.Complete.Arms
