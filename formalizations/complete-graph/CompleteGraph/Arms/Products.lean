module

public import CompleteGraph.Arms.Diagonal
public import Shannon.CodeGrowth

@[expose] public section

/-!
# Restricting a matrix test to an independent code

The first entry has a scalar index. The other two have an extra
coordinate from U, retained through the whole tensor power.
-/

noncomputable section
namespace Shannon.Complete.Arms
open Finset

variable {R α U I : Type} [Field R] [Fintype α] [Fintype U] {d : ℕ}

/-- The complete triple system on a named alphabet. -/
def compatible (x y z : α) : Prop :=
  (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ z ≠ x)

structure Test (R α U : Type) where
  a : α → α → R
  b : α × U → α × U → R
  c : α × U → α × U → R
  value : α → α × U → α × U → R

namespace Test

variable (D : Test R α U)

def form (x : α) (y z : α × U) :=
  ∑ j, ∑ k, ∑ l, D.b j y * D.value l j k * D.c k z * D.a l x

structure Fitted [DecidableEq U] : Prop where
  pure : ∀ x i j, D.form x (x,i) (x,j) = if i = j then 1 else 0
  vanishes : ∀ x y z i j, ¬compatible x y z → D.form x (y,i) (z,j) = 0

def first (w : I → Fin d → α) (l : Fin d → α) (x : I) :=
  ∏ i, D.a (l i) (w x i)

def left (w : I → Fin d → α) (j : Fin d → α × U) (y : I × (Fin d → U)) :=
  ∏ i, D.b (j i) (w y.1 i,y.2 i)

def right (w : I → Fin d → α) (k : Fin d → α × U) (z : I × (Fin d → U)) :=
  ∏ i, D.c (k i) (w z.1 i,z.2 i)

def entry (l : Fin d → α) (j k : Fin d → α × U) := ∏ i, D.value (l i) (j i) (k i)

theorem factor (w : I → Fin d → α) (x : I) (y z : I × (Fin d → U)) :
    ∑ j, ∑ k, ∑ l, D.left w j y * D.entry l j k * D.right w k z * D.first w l x =
    ∏ i, D.form (w x i) (w y.1 i,y.2 i) (w z.1 i,z.2 i) := by
  classical
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [left,right,first,entry,prod_mul_distrib]

variable [DecidableEq U] [DecidableEq I] {D}
theorem Fitted.restrict (h : D.Fitted) {w : I → Fin d → α} (hw : IsCode compatible w)
    (x : I) (y z : I × (Fin d → U)) :
    ∑ j, ∑ k, ∑ l, D.left w j y * D.entry l j k * D.right w k z * D.first w l x =
      if y = z ∧ x = y.1 then 1 else 0 := by
  rw [factor]
  obtain ⟨y,u⟩ := y
  obtain ⟨z,v⟩ := z
  by_cases good : ∀ i, compatible (w x i) (w y i) (w z i)
  · obtain ⟨rfl,rfl⟩ := hw x y z good
    simp only [h.pure,Fintype.prod_ite_zero,prod_const_one,← funext_iff]
    simp
  · have ne : ¬ ((y,u) = (z,v) ∧ x = y) := by
      rintro ⟨e,rfl⟩
      obtain rfl : x = z := congrArg Prod.fst e
      exact good (fun _ => Or.inl ⟨rfl,rfl⟩)
    rw [ite_eq_right ne]
    push Not at good
    obtain ⟨i,hi⟩ := good
    exact prod_eq_zero (mem_univ i) (h.vanishes _ _ _ _ _ hi)

end Test

end Shannon.Complete.Arms
