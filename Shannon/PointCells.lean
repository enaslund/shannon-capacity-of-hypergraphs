module

public import Shannon.Points

@[expose] public section

/-!
# Finite tables for the binary point system

A cell names its two points by their three bits. The hundreds digit of
a path chooses the outer ordered branch. On the left the tens digit is
the next ordered branch. On the right it is a ternary branch. The final
digit splits the second left branch into independent summands and marks
the two additional ordered pairs in the table containing the origin.
The extra table has one more ordered split at label 130.
-/

namespace Shannon.Target.Points.Cells
open Flags

abbrev Cell := Fin 8 × Fin 8
abbrev Table := List (ℕ × List Cell)

def digit (i : Fin 8) : Fin 3 → F :=
  ![(i.val : F),((i.val/2 : ℕ) : F),((i.val/4 : ℕ) : F)]

def col (x y z : Fin 8) : Prop :=
  (x = y ∧ y = z) ∨ x.val ^^^ y.val ^^^ z.val = 0

set_option maxHeartbeats 4000000

theorem col_of : ∀ x y z : Fin 8, (model 3).H (digit x) (digit y) (digit z) →
    col x y z := by unfold model col; decide +kernel

theorem digit_zero : ∀ x : Fin 8, digit x = 0 ↔ x = 0 := by decide +kernel

def large : List Cell := [(1,3),(1,7),(2,3),(2,7),(3,1),(3,2),(3,5),(3,6),
  (5,3),(5,7),(6,3),(6,7),(7,1),(7,2),(7,5),(7,6)]
def eight : List Cell := [(1,2),(1,6),(2,1),(2,5),(5,2),(5,6),(6,1),(6,5)]
def four : List Cell := [(3,4),(4,3),(4,7),(7,4)]
def low : List Cell := [(1,1),(1,5),(2,2),(2,6)]
def high : List Cell := [(5,1),(5,5),(6,2),(6,6)]

def first : Table := [(0,large),(10,eight ++ four),(100,low),(110,high),(120,[(4,4),(7,3)])]
def second : Table := [(0,large),(10,eight),(12,four),(13,[(0,3),(0,7),(3,0),(7,0)]),
  (100,low),(110,high),(120,[(4,4)]),(121,[(4,0)])]

def crossing (i j k : ℕ) : Bool :=
  if i/100 != j/100 || j/100 != k/100 then i/100 + j/100 + k/100 == 1
  else if i == 130 || j == 130 || k == 130 then
    (if i == 130 then 1 else 0) + (if j == 130 then 1 else 0) +
      (if k == 130 then 1 else 0) == 1
  else if i/10 != j/10 || j/10 != k/10 then
    if i/100 == 0 then i/10 + j/10 + k/10 == 1
    else i/10 != j/10 && j/10 != k/10 && i/10 != k/10
  else if i/2 != j/2 || j/2 != k/2 then false
  else i%2 + j%2 + k%2 == 1

theorem proper (i : ℕ) : crossing i i i = false := by
  by_cases h : i = 130
  · subst i
    decide
  simp [crossing,h]
  omega

def origin (i : ℕ) := i = 13 ∨ i = 121

def Mass (L : Table) := ∀ r ∈ L, ∀ x ∈ r.2,
    (x.1 = 0 ∨ x.2 = 0 ↔ origin r.1) ∧ (x.1 ≠ 0 ∨ x.2 ≠ 0)

def Check (L : Table) := ∀ r ∈ L, ∀ s ∈ L, ∀ u ∈ L,
    ∀ x ∈ r.2, ∀ y ∈ s.2, ∀ z ∈ u.2,
    col x.1 y.1 z.1 → col x.2 y.2 z.2 →
      crossing r.1 s.1 u.1 = true ∨ (r.1 = s.1 ∧ s.1 = u.1 ∧ x = y ∧ y = z)

theorem mass₀ : Mass first := by unfold Mass origin; decide +kernel
theorem mass₁ : Mass second := by unfold Mass origin; decide +kernel

private def triple (x y z : Fin 8) :=
  ((x == y && y == z) || (x.val ^^^ y.val ^^^ z.val == 0))

private def allChecked (L : Table) : Bool :=
  L.all fun r => L.all fun s => L.all fun u =>
    crossing r.1 s.1 u.1 || r.2.all fun x => s.2.all fun y => u.2.all fun z =>
      !(triple x.1 y.1 z.1 && triple x.2 y.2 z.2) ||
        (r.1 == s.1 && s.1 == u.1 && x == y && y == z)

private lemma sound {L : Table} (h : allChecked L = true) : Check L := by
  intro r hr s hs u hu x hx y hy z hz h₁ h₂
  unfold allChecked at h
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hr) _ hs) _ hu
  rcases Bool.or_eq_true_iff.mp e with e|e
  · exact .inl e
  have v := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ hx) _ hy) _ hz
  have t (a b c) (hc : col a b c) : triple a b c = true := by
    simpa only [triple,col,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using hc
  rw [t _ _ _ h₁,t _ _ _ h₂] at v
  right
  simpa [and_assoc] using v

def extra : Table := first ++ [(130,[(3,7)])]
theorem extra_ok : Check extra := sound (by decide +kernel)

theorem check₀ : Check first := sound (by decide +kernel)
theorem check₁ : Check second := sound (by decide +kernel)

end Shannon.Target.Points.Cells
