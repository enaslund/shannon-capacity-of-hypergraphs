module

public import Shannon.FlowerSpectrum

@[expose] public section

/-!
# Certificates of excluded readings

A proof that three word families cannot be read together has two
possible conclusions at a leaf. One coordinate already forbids the
reading, or the families fail a test of matching totals through a
center. An internal node distributes a product over a union in one
of the three families and checks both resulting cases.

The low three bits select a leaf or a split and the family to use.
A digit test takes one byte, a count test five, and a split two.
The remaining input is returned on success. Zero signals failure.
-/

namespace Shannon.Flower.Wide.Product
open Parity
namespace Family

variable {q : Shape} {x y z : Word} {a b c : Family}

def hits (d : ℕ) (p : Fin 4 → Bool) : Bool :=
  (d.testBit 0 && p 0) || (d.testBit 1 && p 1) ||
  (d.testBit 2 && p 2) || (d.testBit 3 && p 3)

lemma hit {d : ℕ} {p : Fin 4 → Bool} {i : Fin 4} (h : d.testBit i.val = true)
    (e : p i = true) : hits d p = true := by
  fin_cases i <;> simp [hits] at h e ⊢ <;> simp [h,e]

def clash (q : Shape) (i : ℕ) (a b c : Family) : Bool :=
  !(hits (a.digits q i) fun u => hits (b.digits q i) fun v =>
    hits (c.digits q i) fun w => decide (relation (q i) u v w))

lemma clash_ok {i : ℕ} (e : clash q i a b c = true) (ha : a.Has x)
    (hb : b.Has y) (hc : c.Has z) (r : Reading q x y z) : False := by
  unfold clash at e
  exact Bool.eq_false_iff.mp (Bool.not_eq_true' _ |>.mp e)
    (hit (digit q ha i) (hit (digit q hb i) (hit (digit q hc i) (decide_eq_true (r i)))))

/-- The bits of the path choose a factor at each product. -/
def fork : Family → ℕ → Family × Family
  | .union a b, _ => (a,b)
  | .cross a b, p =>
    if p%2 = 0 then
      let s := a.fork (p/2)
      (s.1.cross b,s.2.cross b)
    else
      let s := b.fork (p/2)
      (a.cross s.1,a.cross s.2)
  | t, _ => (t,.empty)

lemma fork_covers (h : a.Has x) (p : ℕ) : (a.fork p).1.Has x ∨ (a.fork p).2.Has x := by
  induction a generalizing p x with
  | union => exact h
  | cross a b l r =>
    rw [Has] at h
    obtain ⟨u,v,hu,hv,e,rfl⟩ := h
    rw [fork]
    split
    · exact (l hu (p/2)).imp (fun t => ⟨_,_,t,hv,e,rfl⟩) (fun t => ⟨_,_,t,hv,e,rfl⟩)
    · exact (r hv (p/2)).imp (fun t => ⟨_,_,hu,t,e,rfl⟩) (fun t => ⟨_,_,hu,t,e,rfl⟩)
  | empty | unit | single => exact .inl h

def markedAt (d : ℕ) := if d = 31 then 0 else 2^d

def test (q : Shape) : ℕ → Family → Family → Family → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n+1, a, b, c, code =>
    if code = 0 then 0 else
    let i := (code >>> 3) % 32
    let m := (code >>> 8) % 2^32
    let p := (code >>> 3) % 8192
    let t := code >>> 16
    match code % 8 with
    | 0 => if clash q i a b c then code >>> 8 else 0
    | 1 => if separate q m (markedAt i) a b c then code >>> 40 else 0
    | 2 => if separate q m (markedAt i) b c a then code >>> 40 else 0
    | 3 => if separate q m (markedAt i) c a b then code >>> 40 else 0
    | 4 =>
      let s := a.fork p
      test q n s.2 b c (test q n s.1 b c t)
    | 5 =>
      let s := b.fork p
      test q n a s.2 c (test q n a s.1 c t)
    | 6 =>
      let s := c.fork p
      test q n a b s.2 (test q n a b s.1 t)
    | _ => 0

lemma nonzero {n data : ℕ} (h : test q n a b c data ≠ 0) : data ≠ 0 := by
  intro e
  cases n <;> simp [test,e] at h

theorem test_ok {n code : ℕ} (h : test q n a b c code ≠ 0)
    (ha : a.Has x) (hb : b.Has y) (hc : c.Has z) (r : Reading q x y z) : False := by
  induction n generalizing a b c code with
  | zero => exact h rfl
  | succ n ih =>
    have ne := nonzero h
    rw [test,ite_eq_right ne] at h
    dsimp only at h
    split at h
    · split at h
      · exact clash_ok (by assumption) ha hb hc r
      · exact h rfl
    · split at h
      · exact separate_ok (by assumption) ha hb hc r
      · exact h rfl
    · split at h
      · exact separate_ok (by assumption) hb hc ha r.cycle
      · exact h rfl
    · split at h
      · exact separate_ok (by assumption) hc ha hb r.cycle.cycle
      · exact h rfl
    · rcases fork_covers ha ((code >>> 3)%8192) with e|e
      · exact ih (nonzero h) e hb hc
      · exact ih h e hb hc
    · rcases fork_covers hb ((code >>> 3)%8192) with e|e
      · exact ih (nonzero h) ha e hc
      · exact ih h ha e hc
    · rcases fork_covers hc ((code >>> 3)%8192) with e|e
      · exact ih (nonzero h) ha hb e
      · exact ih h ha hb e
    · exact h rfl

end Family
end Shannon.Flower.Wide.Product
