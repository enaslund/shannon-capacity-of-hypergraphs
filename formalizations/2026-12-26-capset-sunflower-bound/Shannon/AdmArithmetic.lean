module

public import Shannon.AdmFaces
public import Shannon.AdmWeights
public import Shannon.LogTangent
public import Shannon.A2Lookup

@[expose] public section

/-!
# Arithmetic on the faces of a signed product

A zero reference discards that summand. In particular a coordinate
missing from a face need never occur in a logarithm. Positive references
use the same packed tangent estimates as the binary calculation.
-/

namespace Shannon.Adm.Partition
open Tensor Tangent AdmCircuit

abbrev Term := Tangent.Price
abbrev Hint := List ℕ
abbrev Box := Bounded

def OK (y : ℕ → ℝ) (p : Term) (u : ℝ) :=
  0 ≤ u ∧ (0 < p.ref → Price.Valid y p u)

def frac := Price.fixed
def prod := Price.mul
def add (a b : Term) :=
  if a.ref == 0 then b else if b.ref == 0 then a else Price.add a b

def atVar (r : Hint) := Price.direct (fun i => (lookup r i).getD scale)
def atInv (r : Hint) := Price.inverse (fun i => (lookup r i).getD scale)

variable {y : ℕ → ℝ} {p q : Term} {u v : ℝ}

lemma OK.weaken (h : OK y p u) (hu : u ≤ v) : OK y p v :=
  ⟨h.1.trans hu,fun e => (h.2 e).mono hu⟩

lemma OK.prod (h : OK y p u) (k : OK y q v) : OK y (prod p q) (u*v) := by
  refine ⟨mul_nonneg h.1 k.1,fun e => ?_⟩
  have hp : 0 < p.ref := Nat.pos_of_ne_zero (by
    intro a
    simp [Partition.prod,Price.mul,a] at e)
  have hq : 0 < q.ref := Nat.pos_of_ne_zero (by
    intro a
    simp [Partition.prod,Price.mul,a] at e)
  exact (h.2 hp).mul (k.2 hq)

lemma OK.add (hy : Box y) (h : OK y p u) (k : OK y q v) :
    OK y (add p q) (u+v) := by
  unfold Partition.add
  split
  · exact k.weaken (le_add_of_nonneg_left h.1)
  next hp =>
    split
    · exact h.weaken (le_add_of_nonneg_right k.1)
    next hq =>
      simp only [beq_iff_eq] at hp hq
      exact ⟨add_nonneg h.1 k.1,fun _ => Price.Valid.add hy
        (h.2 (Nat.pos_of_ne_zero hp)) (k.2 (Nat.pos_of_ne_zero hq))⟩

lemma frac_ok {m n : ℕ} (hn : 0 < n) : OK y (frac m n) ((m:ℝ)/n) := by
  refine ⟨by positivity,fun h => Price.valid_fixed y ?_ hn⟩
  exact Nat.pos_of_ne_zero (by intro e; simp [frac,Price.fixed,e] at h)

def zero := frac 0 1
def one := frac 1 1

lemma zero_ok : OK y zero 0 := by simpa [zero] using frac_ok (y := y) (m := 0) (by decide : 0 < 1)
lemma one_ok : OK y one 1 := by simpa [one] using frac_ok (y := y) (m := 1) (by decide : 0 < 1)

def Tracks (y : ℕ → ℝ) (t : Tr Term) (p : Tr ℝ) :=
  OK y t.a p.a ∧ OK y t.b p.b ∧ OK y t.c p.c

def Supports (V : Global adm) (y : ℕ → ℝ) (t : Tr Term) :=
  ∃ p, Tracks y t p ∧ Lower V p

def choose (a : Tr Term) (i : ℕ) := if i%2 = 1 then a.swap else a

lemma Supports.swap {V : Global adm} {a : Tr Term} (h : Supports V y a) :
    Supports V y a.swap := by
  obtain ⟨r,⟨h₁,h₂,h₃⟩,hr⟩ := h
  exact ⟨r.swap,⟨h₁,h₃,h₂⟩,lower_swap V hr⟩

lemma Supports.choose {V : Global adm} {a : Tr Term} (h : Supports V y a) (i : ℕ) :
    Supports V y (choose a i) := by
  unfold Partition.choose
  split
  · exact h.swap
  · exact h

def dot (p q : Tr Term) := add (add (prod p.a q.a) (prod p.b q.b)) (prod p.c q.c)

def onUnit (x : Hint) : Tr Term := ⟨atVar x 2,atVar x 2,atVar x 2⟩
def onEnd (x : Hint) : Tr Term :=
  ⟨prod (frac 1 2) (atInv x 0),frac 1 2,frac 1 2⟩

end Shannon.Adm.Partition
