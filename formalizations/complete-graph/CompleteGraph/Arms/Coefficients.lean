module

public import CompleteGraph.Arms.Change

@[expose] public section

/-!
# The coefficient blocks in the new basis

The common coordinate uses one constant and a delta function at each
finite letter. Every nonconstant coefficient uses an anchor column
and a pivot row. The constant also uses the diagonal.
-/

noncomputable section
namespace Shannon.Complete.Arms
open Finset

variable {m : ℕ} {M : Type} [Ring M]
variable (G : Affine m → M)

def X (m : ℕ) (M : Type) [Ring M] : Matrix (Letter m) Bool M :=
  Matrix.of fun j i => (1 : Square m M) j (anchor m i)

def Y (m : ℕ) (M : Type) [Ring M] : Matrix Bool (Letter m) M :=
  Matrix.of fun i j => (1 : Square m M) (some (pivot m i)) j

def pad (x : Letter m) := X m M * D G x * Y m M

lemma PX : P G * X m M = B G := by
  ext x i
  simp [X,Matrix.mul_apply,Matrix.one_apply,P_anchor]

lemma YQ : Y m M * Q G = C G := by
  ext i y
  simp [Y,Matrix.mul_apply,Matrix.one_apply,Q_pivot]

lemma Frame.recover {G : Affine m → M} (h : Frame G) (x : Letter m) :
    P G * (1 - pad G x) * Q G = 1 - B G * D G x * C G := by
  rw [mul_sub,mul_one,sub_mul,h.PQ,pad,← Matrix.mul_assoc,← Matrix.mul_assoc,PX,
    Matrix.mul_assoc _ (Y m M),YQ]

def coefficient : Letter m → Square m M
  | none => 1 - pad G none
  | some i => pad G none - pad G (some i)

def common (R : Type) [Field R] (l x : Letter m) : R :=
  match l with
  | none => 1
  | some i => if x = some i then 1 else 0

def high (j k : Letter m) : Prop :=
  (∃ p, j = anchor m p) ∧ ∃ q, k = some (pivot m q)

lemma support_pad {j k : Letter m} (cheap : ¬high j k) (x : Letter m) :
    pad G x j k = 0 := by
  simp only [pad,Matrix.mul_apply,X,Y,Matrix.of_apply,Matrix.one_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases eq : some (pivot m q) = k
  · have ne (p) : j ≠ anchor m p := fun e => cheap ⟨⟨p,e⟩,q,eq.symm⟩
    simp [ne]
  · simp [eq]

theorem support {l j k : Letter m} (nz : coefficient G l j k ≠ 0) :
    (l = none ∧ j = k) ∨ high j k := by
  by_cases e : high j k
  · exact Or.inr e
  left
  cases l with
  | none =>
    refine ⟨rfl,?_⟩
    by_contra h
    simp [coefficient,support_pad G e,h] at nz
  | some i =>
    simp [coefficient,support_pad G e] at nz

end Shannon.Complete.Arms
