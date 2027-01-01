module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Clifford generators

Doubling the block size realizes the Clifford relations directly over any
field, including characteristic two. To add the closing generator we choose
a prime dividing both s+2 and (s-1)(s+2)/2, where s = n-3.
-/

namespace Shannon.Complete.Arms
open Matrix Finset

variable {M U : Type} {s : ℕ} [Ring M]

structure Generators (F : Fin s → M) : Prop where
  square : ∀ i, F i * F i = 1
  cross : ∀ i j, i ≠ j → F i * F j + F j * F i = 1

/-- The old generator A becomes [[A,1],[0,-A]]. The new one swaps the halves. -/
theorem generators (R : Type) [Field R] (s : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
      (F : Fin s → Matrix U U R), Generators F := by
  induction s with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨U,_,_,_,F,h⟩ := ih
    let H : Fin (s+1) → Matrix (U ⊕ U) (U ⊕ U) R := Fin.cases
      (fromBlocks 0 1 1 0)
      (fun i => fromBlocks (F i) 1 0 (-F i))
    refine ⟨U ⊕ U,inferInstance,inferInstance,inferInstance,H,?_,?_⟩
    · intro i
      cases i using Fin.cases <;>
        simp [H,fromBlocks_multiply,h.square,fromBlocks_one]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [H,fromBlocks_multiply,fromBlocks_add,fromBlocks_one]
      intro ne
      rw [h.cross _ _ ne,fromBlocks_one]

def triangle (s : ℕ) := s*(s+1)/2

lemma twice_triangle (s : ℕ) : 2 * triangle s = s*(s+1) := by
  have : s*(s+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show s%2 = 0 ∨ (s+1)%2 = 0 by omega) with h | h <;> simp [h]
  unfold triangle
  omega

lemma triangle_succ (s : ℕ) : triangle (s+1) = triangle s + s + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add 2,mul_add 2,twice_triangle,twice_triangle]
  ring

theorem characteristic (s : ℕ) (hs : 0 < s) :
    ∃ p : ℕ, Nat.Prime p ∧ ((s+2 : ℕ) : ZMod p) = 0 ∧
      ((triangle s : ℕ) : ZMod p) = 1 := by
  suffices ∃ a b : ℕ, 1 < a ∧ a ∣ s+2 ∧ triangle s = a*b + 1 by
    obtain ⟨a,b,ha,hd,he⟩ := this
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
    refine ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd),?_⟩
    rw [he,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hpa]
    simp
  rcases Nat.even_or_odd s with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨j+1,j+j-1,by omega,⟨2,by omega⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_triangle]
    cases j with
    | zero => omega
    | succ j =>
      rw [show j.succ + j.succ - 1 = j+j+1 by omega]
      ring
  · refine ⟨2*j+1+2,j,by omega,dvd_refl _,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_triangle]
    ring

namespace Generators

variable {F : Fin s → M} (h : Generators F)
include h

lemma total_square (L : Finset (Fin s)) :
    (∑ i ∈ L, F i) * (∑ i ∈ L, F i) = (triangle L.card : M) := by
  induction L using Finset.induction_on with
  | empty => simp [triangle]
  | @insert i L hi ih =>
    have e : F i * (∑ j ∈ L, F j) + (∑ j ∈ L, F j) * F i = (L.card:M) := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      calc
        _ = ∑ _j ∈ L, (1:M) := sum_congr rfl fun j hj =>
          h.cross _ _ (by rintro rfl; exact hi hj)
        _ = _ := by simp
    rw [sum_insert hi,card_insert_of_notMem hi,triangle_succ]
    push_cast
    rw [add_mul,mul_add,mul_add,h.square,ih]
    rw [← e]
    abel

lemma total_cross (j : Fin s) :
    (∑ i, F i) * F j + F j * (∑ i, F i) = (s:M)+1 := by
  rw [sum_mul,mul_sum,← sum_add_distrib]
  calc
    _ = ∑ i, ((1:M) + if i = j then 1 else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases e : i = j
      · simp [e,h.square]
      · simp [h.cross _ _ e,e]
    _ = _ := by simp [sum_add_distrib]

end Generators
end Shannon.Complete.Arms
