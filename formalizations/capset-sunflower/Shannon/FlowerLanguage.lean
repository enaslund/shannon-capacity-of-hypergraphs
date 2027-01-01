module

public import Shannon.FlowerGates
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# Word families on subsets of positions

Assignments use four slots at each position, repeating letters on a
smaller alphabet. A subset of positions controls both the reading
relation and the product of weights. Prices can therefore be carried
between different orders by inserting one position at a time.
-/

namespace Shannon.Flower.Wide
open Tensor Region Trees

variable {b : Book} {M : Panel b} {α : Type} {D : Host α}
  {p r : α → Prop} {a : Quote}

/-- A price is attainable inside the specified part of a carrier. -/
def Paid (M : Panel b) (D : Host α) (p : α → Prop) (a : Quote) :=
  ∃ x, Can M.V D p x ∧ M.L a x

lemma Paid.empty : Paid M D p .idle := ⟨0, Can.zero, M.zero⟩

lemma Paid.weaken (h : Paid M D p a) (j : ∀ x, p x → r x) : Paid M D r a := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨v, hv.weaken j, e⟩

instance decidableReading (g : Kind) :
    ∀ x y z, Decidable (g.model.H x y z) := by
  cases g
  · change ∀ i j k : Fin 2, Decidable (S2 i j k)
    unfold S2
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (Ak 2 i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Corners.evenRel i j k)
    infer_instance
  · change ∀ i j k : Fin 4, Decidable (Cube.shellRel i j k)
    unfold Cube.shellRel
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (segment.H i j k)
    unfold segment Cube.segment
    infer_instance
  · change ∀ i j k : Fin 3, Decidable (C3 i j k)
    unfold C3
    infer_instance

namespace Parity

abbrev Word := ℕ → Fin 4

def bits (m : ℕ) := m.bitIndices.toFinset

def rel (g : Kind) (x y z : Fin 4) : Prop :=
  g.model.H (Fin.ofNat g.size x.val) (Fin.ofNat g.size y.val) (Fin.ofNat g.size z.val)

instance (g x y z) : Decidable (rel g x y z) := by unfold rel; infer_instance

end Parity
end Shannon.Flower.Wide

/-!
## Unions and products on disjoint positions

We use zero as the blank symbol on every alphabet. Thus the binary
alphabet is exchanged on the way to the physical carrier. A description
uses unions and products on disjoint sets of positions. It also records
an upper bound on each possible one-letter projection.

A reading through a blank word preserves an activation count at every
position. The corner alphabet has two possible center symbols and one
additional symbol which contributes zero but is not a center symbol.
-/

namespace Shannon.Flower.Wide.Product
open Parity

structure Shape where
  alphabet : ℕ → Kind
  standard : ℕ

instance : CoeFun Shape (fun _ => ℕ → Kind) := ⟨Shape.alphabet⟩

def physical (g : Kind) (x : Fin 4) : Fin 4 :=
  if g = .bin then if x = 0 then 1 else 0 else x

def relation (g : Kind) (x y z : Fin 4) : Prop :=
  rel g (physical g x) (physical g y) (physical g z)

instance (g x y z) : Decidable (relation g x y z) := by unfold relation; infer_instance

def Center (g : Kind) (x : Fin 4) : Bool :=
  match g with
  | .line | .trit => true
  | .corner => x == 0 || x == 1
  | _ => x == 0

def activity (g : Kind) (x : Fin 4) : ℕ :=
  match g with
  | .bin => if x = 0 then 0 else 1
  | .tri => x.val % 3
  | .shell => if x = 0 then 0 else if x = 3 then 2 else 1
  | .corner => if x = 3 then 1 else 0
  | .line | .trit => 0

lemma blank_center (g : Kind) : Center g 0 = true := by cases g <;> rfl
lemma blank_activity (g : Kind) : activity g 0 = 0 := by cases g <;> rfl

lemma rotate (g : Kind) :
    ∀ a b c, relation g a b c → relation g b c a ∧ relation g b a c := by
  cases g <;> decide +kernel

lemma through (g : Kind) :
    ∀ a b c, Center g a = true → relation g a b c → activity g b = activity g c := by
  cases g <;> decide +kernel

def merge (x y : Word) : Word := fun i => if x i = 0 then y i else x i
def Apart (x y : Word) := ∀ i, x i = 0 ∨ y i = 0

def letter (i : ℕ) (u : Fin 4) : Word := fun j => if i = j then u else 0

inductive Family
  | empty
  | unit
  | single (i : ℕ) (u : Fin 4)
  | union (a b : Family)
  | cross (a b : Family)

namespace Family

def Has : Family → Word → Prop
  | .empty, _ => False
  | .unit, w => w = (fun _ => 0)
  | .single i d, w => w = letter i d
  | .union a b, w => a.Has w ∨ b.Has w
  | .cross a b, w => ∃ x y, a.Has x ∧ b.Has y ∧ Apart x y ∧ w = merge x y

/-- Positions that can carry a nonblank, those that must, and
positions that can carry a noncentral letter. -/
structure Info where
  live : ℕ
  forced : ℕ
  outside : ℕ

def info (q : Shape) : Family → Info
  | .empty | .unit => ⟨0, 0, 0⟩
  | .single i u =>
    let v := if u = 0 then 0 else 2 ^ i
    ⟨v, v, if Center (q i) u then 0 else 2 ^ i⟩
  | .union a b =>
    let x := info q a
    let y := info q b
    ⟨x.live ||| y.live, x.forced &&& y.forced, x.outside ||| y.outside⟩
  | .cross a b =>
    let x := info q a
    let y := info q b
    ⟨x.live ||| y.live, x.forced ||| y.forced, x.outside ||| y.outside⟩

variable {a b : Family} {x y : Word}

lemma facts (q : Shape) (h : a.Has x) (i : ℕ) :
    (x i ≠ 0 → (a.info q).live.testBit i = true) ∧
    ((a.info q).forced.testBit i = true → x i ≠ 0) ∧
    ((a.info q).outside.testBit i = false → Center (q i) (x i) = true) := by
  induction a generalizing x with
  | empty => exact False.elim h
  | unit =>
    rw [show x = _ from h]
    simp [info, blank_center]
  | single j d =>
    rw [show x = _ from h]
    by_cases e : j = i
    · subst j
      by_cases hd : d = 0
      · simp [info, letter, hd, blank_center]
      by_cases hu : Center (q i) d = true <;>
        simp [info, letter, hu, hd]
    · simp only [letter, ite_eq_right e, info]
      split_ifs <;> simp [blank_center, e]
  | union a b l r =>
    simp only [info, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      Bool.or_eq_false_iff]
    rcases (show a.Has x ∨ b.Has x from h) with e|e
    · obtain ⟨u, v, w⟩ := l e
      exact ⟨fun d => .inl (u d), fun d => v d.1, fun d => w d.1⟩
    · obtain ⟨u, v, w⟩ := r e
      exact ⟨fun d => .inr (u d), fun d => v d.2, fun d => w d.2⟩
  | cross a b l r =>
    rw [Has] at h
    obtain ⟨v, w, p, s, e, rfl⟩ := h
    obtain ⟨l₁, l₂, l₃⟩ := l p
    obtain ⟨r₁, r₂, r₃⟩ := r s
    simp only [info, merge, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff]
    split
    next u =>
      exact ⟨fun d => .inr (r₁ d), fun d => r₂ (d.resolve_left (fun h => l₂ h u)),
        fun d => r₃ d.2⟩
    next u => exact ⟨fun _ => .inl (l₁ u), fun _ => u, fun d => l₃ d.1⟩

/-- The nonblank digits are stored in a single bit set. -/
def marks : Family → ℕ
  | .empty | .unit => 0
  | .single i u => 2 ^ (4 * i + u.val)
  | .union a b | .cross a b => a.marks ||| b.marks

lemma marked (h : a.Has x) (i : ℕ) (e : x i ≠ 0) :
    a.marks.testBit (4 * i + (x i).val) = true := by
  induction a generalizing x with
  | empty => exact False.elim h
  | unit => exact (e (congrFun (show x = _ from h) i)).elim
  | single j d =>
    rw [Has] at h
    subst x
    have hj : j = i := by by_contra hj; simp [letter, hj] at e
    simp [marks, hj, letter]
  | union a b l r =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true]
    exact Or.imp (fun p => l p e) (fun p => r p e) (show a.Has x ∨ b.Has x from h)
  | cross a b l r =>
    rw [Has] at h
    obtain ⟨v, w, p, s, _, rfl⟩ := h
    rw [marks, Nat.testBit_or, Bool.or_eq_true]
    unfold merge at e ⊢
    by_cases e₀ : v i = 0 <;> simp only [e₀, ↓reduceIte] at e ⊢
    · exact .inr (r s e)
    · exact .inl (l p e)

def digits (q : Shape) (a : Family) (i : ℕ) :=
  (((a.marks >>> (4 * i)) % 16) ||| (if (a.info q).forced.testBit i then 0 else 1))

lemma digit (q : Shape) (h : a.Has x) (i : ℕ) :
    (a.digits q i).testBit (x i).val = true := by
  rw [digits, Nat.testBit_or, Bool.or_eq_true]
  by_cases e : x i = 0
  · have ha : (a.info q).forced.testBit i = false :=
      Bool.eq_false_iff.mpr fun b => (facts q h i).2.1 b e
    right
    simp [ha, e]
  · left
    rw [show 16 = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    rw [decide_eq_true (x i).isLt, Bool.true_and]
    simpa only [add_comm] using marked h i e

end Family
end Shannon.Flower.Wide.Product
