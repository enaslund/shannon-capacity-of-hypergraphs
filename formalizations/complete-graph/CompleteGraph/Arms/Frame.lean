module

public import Mathlib.Algebra.Field.ZMod
public import CompleteGraph.Arms.Generators
public import CompleteGraph.Arms.Prices

@[expose] public section

/-!
# The finite letters, with their matrix coordinates

The n = m+4 letters are infinity, zero, the negative sum of all
generators, and m+1 individual generators. Four distinguished slots
will be used in the change of basis.
-/

noncomputable section
namespace Shannon.Complete.Arms

abbrev Active (m : ℕ) := Option (Fin (m+1))
abbrev Affine (m : ℕ) := Option (Active m)
abbrev Letter (m : ℕ) := Option (Affine m)

variable {m : ℕ} {M R U : Type} [Ring M]

lemma card_letter (m : ℕ) : Fintype.card (Letter m) = m+4 := by
  simp [Letter,Affine,Active]

def anchor (m : ℕ) : Bool → Letter m
  | false => some none
  | true => none

def pivot (m : ℕ) : Bool → Affine m
  | false => some none
  | true => some (some 0)

structure Frame (G : Affine m → M) : Prop where
  size : ((m+1+2 : ℕ) : M) = 0
  zero : G none = 0
  square : ∀ i, G (some i) * G (some i) = 1
  total : ∑ i, G i = 0
  dist : ∀ i j, i ≠ j → (G i - G j) * (G i - G j) = 1

theorem frame_of_generators {F : Fin (m+1) → M} (h : Generators F)
    (h₁ : ((m+1+2 : ℕ) : M) = 0) (h₂ : (triangle (m+1) : M) = 1) :
    ∃ G : Affine m → M, Frame G := by
  let T := ∑ i, F i
  let A : Active m → M := fun i => i.elim (-T) F
  have sq (i) : A i * A i = 1 := by
    cases i with
    | some i => exact h.square i
    | none =>
      change -T * -T = 1
      rw [neg_mul_neg,show T*T = (triangle (m+1):M) by
        simpa using h.total_square Finset.univ,h₂]
  have anti (j) : -T * F j + F j * -T = 1 := by
    rw [neg_mul,mul_neg,← neg_add,show T * F j + F j * T = _ from h.total_cross j]
    rw [Nat.cast_add,Nat.cast_ofNat] at h₁
    rw [show ((m+1:ℕ):M) = -(2:M) from eq_neg_of_add_eq_zero_left h₁]
    rw [one_add_one_eq_two.symm]; abel
  have pair (i j) (ne : i ≠ j) : A i * A j + A j * A i = 1 := by
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j => exact anti j
    | some i =>
      cases j with
      | none => rw [add_comm]; exact anti i
      | some j => exact h.cross i j (by simpa using ne)
  refine ⟨fun i => i.elim 0 A, h₁,rfl,sq,?_,?_⟩
  · rw [Fintype.sum_option,Fintype.sum_option]
    change 0 + (-T + T) = 0
    simp
  · intro i j ne
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j =>
        change (0 - A j) * (0 - A j) = 1
        simp [sq]
    | some i =>
      cases j with
      | none =>
        change (A i - 0) * (A i - 0) = 1
        simp [sq]
      | some j =>
        change (A i - A j) * (A i - A j) = 1
        calc
          _ = A i * A i + A j * A j - (A i * A j + A j * A i) := by noncomm_ring
          _ = 1 := by rw [sq,sq,pair i j (by simpa using ne)]; simp

theorem frame (m : ℕ) :
    ∃ (R U : Type) (_ : Field R) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
      (G : Affine m → Matrix U U R), Frame G := by
  obtain ⟨p,hp,h₁,h₂⟩ := characteristic (m+1) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,_,_,_,F,hF⟩ := generators (ZMod p) (m+1)
  refine ⟨ZMod p,U,inferInstance,inferInstance,inferInstance,inferInstance,
    frame_of_generators hF ?_ ?_⟩
  · simpa only [map_natCast,map_zero] using congrArg (Matrix.scalar U) h₁
  · simpa only [map_natCast,map_one] using congrArg (Matrix.scalar U) h₂

end Shannon.Complete.Arms
