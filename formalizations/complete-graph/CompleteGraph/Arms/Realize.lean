module

public import CompleteGraph.Arms.Coefficients

@[expose] public section

/-!
# Interpreting the blocks as a test over the scalar field
-/

noncomputable section
namespace Shannon.Complete.Arms
open Finset

variable {m : ℕ} {R U : Type} [Field R] [Fintype U] [DecidableEq U]
variable (G : Affine m → Matrix U U R)

def test : Test R (Letter m) U where
  a := common R
  b j y := P G y.1 j.1 y.2 j.2
  c k z := Q G k.1 z.1 k.2 z.2
  value l j k := coefficient G l j.1 k.1 j.2 k.2

lemma common_sum (x y z : Letter m) (a b : R) (i j : U) :
    ∑ l, a * coefficient G l y z i j * b * common R l x =
      a * (1 - pad G x : Square m (Matrix U U R)) y z i j * b := by
  rw [Fintype.sum_option]
  cases x with
  | none => simp [common,coefficient]
  | some x =>
    simp only [common,coefficient,Option.some.injEq,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    rw [← add_mul,← mul_add]
    simp only [Matrix.sub_apply]
    congr 2
    abel

omit [DecidableEq U] in
lemma flatten (S T : Square m (Matrix U U R)) (y z : Letter m) (i j : U) :
    (S*T) y z i j = ∑ v : Letter m × U, S y v.1 i v.2 * T v.1 z v.2 j := by
  simp only [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem scalar_form (x y z : Letter m) (i j : U) :
    (test G).form x (y,i) (z,j) = (P G * (1 - pad G x) * Q G) y z i j := by
  simp only [Test.form,test,common_sum,flatten,sum_mul]
  rw [sum_comm]

theorem Frame.fitted {G : Affine m → Matrix U U R} (h : Frame G) : (test G).Fitted where
  pure x i j := by
    rw [scalar_form,h.recover,Frame.pure,Matrix.one_apply]
  vanishes x y z i j bad := by
    rw [scalar_form,h.recover,h.vanishes x y z bad]
    rfl

end Shannon.Complete.Arms
