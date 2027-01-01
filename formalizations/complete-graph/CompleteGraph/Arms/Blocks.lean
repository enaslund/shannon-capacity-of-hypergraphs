module

public import CompleteGraph.Arms.Frame

@[expose] public section

/-!
# A matrix on the two lists for each common letter

The correction factors through two columns and two rows. Its diagonal
is the identity away from the common letter. Its row and column at the
common letter both vanish.
-/

noncomputable section
namespace Shannon.Complete.Arms

variable {m : ℕ} {M : Type} [Ring M]
variable (G : Affine m → M)

def col : Letter m → Bool → M
  | none, false => 0
  | none, true => 1
  | some _, false => 1
  | some i, true => G i

def orth : Letter m → Bool → M
  | none, false => 1
  | none, true => 0
  | some i, false => G i
  | some _, true => -1

def B := Matrix.of (col G)
def C := Matrix.of fun i x => col G x i
def D (x : Letter m) := Matrix.of fun i j => orth G x i * orth G x j

def diff : Letter m → Letter m → M
  | none, none => 0
  | some _, none => -1
  | none, some _ => 1
  | some i, some j => G i - G j

lemma diff_self (x : Letter m) : diff G x x = 0 := by cases x <;> simp [diff]

lemma correction (x y z : Letter m) :
    (B G * D G x * C G) y z = diff G x y * diff G x z := by
  have l : ∑ i, col G y i * orth G x i = diff G x y := by
    cases x <;> cases y <;> simp [col,orth,diff,sub_eq_add_neg,add_comm]
  have r : ∑ i, orth G x i * col G z i = diff G x z := by
    cases x <;> cases z <;> simp [col,orth,diff,sub_eq_add_neg,add_comm]
  rw [← l,← r,Finset.mul_sum]
  simp only [Matrix.mul_apply,B,D,C,Matrix.of_apply,Finset.sum_mul,mul_assoc]

namespace Frame

variable {G} (h : Frame G)
include h

theorem CB : C G * B G = 0 := by
  ext i j
  have size : (m:M) + 1 + 1 + 1 = 0 := by
    rw [add_assoc ((m:M)+1),one_add_one_eq_two]
    simpa using h.size
  cases i <;> cases j <;>
    simp only [C,B,Matrix.mul_apply,Matrix.of_apply,Matrix.zero_apply,
      Fintype.sum_option,col,mul_one,one_mul,mul_zero,zero_add]
  · simpa [add_comm,add_left_comm,add_assoc] using size
  · simpa [Fintype.sum_option,h.zero] using h.total
  · simpa [Fintype.sum_option,h.zero] using h.total
  · simp only [h.zero,mul_zero,zero_add,h.square,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    rw [← size]
    abel

theorem off (x y : Letter m) (hne : x ≠ y) : diff G x y * diff G x y = 1 := by
  cases x <;> cases y <;> simp_all only [diff,ne_eq,not_true_eq_false,Option.some.injEq,
    neg_mul_neg,one_mul]
  exact h.dist _ _ hne

omit h in
theorem pure (x : Letter m) : (1 - B G * D G x * C G : Matrix (Letter m) (Letter m) M) x x = 1 := by
  simp [correction,diff_self]

theorem vanishes (x y z : Letter m) (bad : ¬compatible x y z) :
    (1 - B G * D G x * C G : Matrix (Letter m) (Letter m) M) y z = 0 := by
  rw [Matrix.sub_apply,Matrix.one_apply,correction]
  by_cases e : y = z
  · subst z
    have ne : x ≠ y := fun eq => bad (Or.inl ⟨eq,rfl⟩)
    simp [h.off x y ne]
  · rw [ite_eq_right e]
    by_cases a : x = y
    · simp [a,diff_self]
    · have b : z = x := by
        by_contra b
        exact bad (Or.inr ⟨a,e,b⟩)
      simp [b,diff_self]

end Frame
end Shannon.Complete.Arms
