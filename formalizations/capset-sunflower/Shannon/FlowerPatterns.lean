module

public import Shannon.FlowerSpectrum

@[expose] public section

/-!
# Excluding forbidden readings at a gate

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
  fin_cases i <;> simp [hits] at h e ⊢ <;> simp [h, e]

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
  | .union a b, _ => (a, b)
  | .cross a b, p =>
    if p % 2 = 0 then
      let s := a.fork (p / 2)
      (s.1.cross b, s.2.cross b)
    else
      let s := b.fork (p / 2)
      (a.cross s.1, a.cross s.2)
  | t, _ => (t, .empty)

lemma fork_covers (h : a.Has x) (p : ℕ) : (a.fork p).1.Has x ∨ (a.fork p).2.Has x := by
  induction a generalizing p x with
  | union => exact h
  | cross a b l r =>
    rw [Has] at h
    obtain ⟨u, v, hu, hv, e, rfl⟩ := h
    rw [fork]
    split
    · exact (l hu (p / 2)).imp (fun t => ⟨_, _, t, hv, e, rfl⟩) (fun t => ⟨_, _, t, hv, e, rfl⟩)
    · exact (r hv (p / 2)).imp (fun t => ⟨_, _, hu, t, e, rfl⟩) (fun t => ⟨_, _, hu, t, e, rfl⟩)
  | empty | unit | single => exact .inl h

def markedAt (d : ℕ) := if d = 31 then 0 else 2 ^ d

def test (q : Shape) : ℕ → Family → Family → Family → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, a, b, c, code =>
    if code = 0 then 0 else
    let i := (code >>> 3) % 32
    let m := (code >>> 8) % 2 ^ 32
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
  cases n <;> simp [test, e] at h

theorem test_ok {n code : ℕ} (h : test q n a b c code ≠ 0)
    (ha : a.Has x) (hb : b.Has y) (hc : c.Has z) (r : Reading q x y z) : False := by
  induction n generalizing a b c code with
  | zero => exact h rfl
  | succ n ih =>
    have ne := nonzero h
    rw [test, ite_eq_right ne] at h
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
    · rcases fork_covers ha ((code >>> 3) % 8192) with e|e
      · exact ih (nonzero h) e hb hc
      · exact ih h e hb hc
    · rcases fork_covers hb ((code >>> 3) % 8192) with e|e
      · exact ih (nonzero h) ha e hc
      · exact ih h ha e hc
    · rcases fork_covers hc ((code >>> 3) % 8192) with e|e
      · exact ih (nonzero h) ha hb e
      · exact ih h ha hb e
    · exact h rfl

end Family
end Shannon.Flower.Wide.Product

/-!
## Checking all forbidden patterns at a gate

The table lists unordered triples, with repetitions. We verify
exhaustiveness on each finite alphabet. The exclusion certificates
then need to be checked in only one ordering.
-/

namespace Shannon.Flower.Wide.Product
open Parity

inductive Gate
  | sum
  | form (kind : Kind)

abbrev Triple := ℕ × ℕ × ℕ

namespace Gate

def last : Gate → ℕ
  | .sum => 1
  | .form g => g.last

abbrev Index (g : Gate) := Fin (g.last + 1)

def permits : (g : Gate) → Weak g.Index
  | .sum => Region.split false
  | .form g => g.model.H

instance (g : Gate) : ∀ i j k, Decidable (g.permits i j k) := by
  cases g with
  | sum =>
    change ∀ i j k : Fin 2, Decidable (Region.split false i j k)
    unfold Region.split
    simp
    infer_instance
  | form g => exact decidableReading g

def banned : Gate → List Triple
  | .sum => [(0, 0, 1), (0, 1, 1)]
  | .form .bin => [(0, 1, 1)]
  | .form .tri => [(0, 0, 1), (0, 0, 2), (0, 1, 2)]
  | .form .corner =>
    [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 2, 3),
      (1, 1, 2), (1, 1, 3), (1, 2, 3)]
  | .form .shell => [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2),
    (0, 1, 3), (0, 2, 3), (1, 2, 2), (1, 3, 3)]
  | .form .line => [(0, 0, 1), (0, 0, 2), (0, 1, 1), (1, 1, 2)]
  | .form .trit => [(0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 2, 2), (1, 1, 2), (1, 2, 2)]

def orderings (i j k : ℕ) : List Triple :=
  [(i, j, k), (j, k, i), (k, i, j), (j, i, k), (i, k, j), (k, j, i)]

lemma exhaustive (g : Gate) : ∀ i j k, g.permits i j k ∨
    ∃ t ∈ g.banned, t ∈ orderings i j k := by
  cases g with
  | sum => decide +kernel
  | form g => cases g <;> decide +kernel

def overlay : Family → Family → Family
  | .empty, a | a, .empty => a
  | a, c => a.union c

lemma covers {a b : Family} {x : Word} (h : a.Has x ∨ b.Has x) :
    (overlay a b).Has x := by
  unfold overlay
  split
  · rcases h with e|e
    · exact False.elim e
    · exact e
  · rcases h with e|e
    · exact e
    · exact False.elim e
  · exact h

def join (g : Gate) (a : ℕ → Family) :=
  collect overlay g.last fun i => a i

lemma member {g : Gate} {a : ℕ → Family} {x : Word} (i : g.Index) (e : (a i).Has x) :
    (g.join a).Has x := by
  have h (n : ℕ) (f : Fin (n + 1) → Family) (j : Fin (n + 1)) :
      (f j).Has x → (collect overlay n f).Has x := by
    induction n with
    | zero => rw [Fin.eq_zero j]; exact id
    | succ n ih =>
      rw [collect]
      refine Fin.lastCases ?_ (fun k hk => ?_) j
      · exact fun hu => covers (.inr hu)
      · exact covers (.inl (ih _ k hk))
  exact h g.last _ i e

def excludes (q : Shape) (a : ℕ → Family) (t : Triple) :=
  ∀ x y z, (a t.1).Has x → (a t.2.1).Has y → (a t.2.2).Has z → Reading q x y z → False

def verify (q : Shape) (a : ℕ → Family) (code : ℕ) (t : Triple) : ℕ :=
  match a t.1, a t.2.1, a t.2.2 with
  | .empty, _, _ | _, .empty, _ | _, _, .empty => code
  | u, v, w => Family.test q 128 u v w code

variable {q : Shape} {a : ℕ → Family} {code : ℕ}

private lemma verify_ok {t : Triple} (h : verify q a code t ≠ 0) :
    code ≠ 0 ∧ excludes q a t := by
  unfold verify at h
  split at h
  · exact ⟨h, fun _ _ _ hx _ _ _ => by rw [show a t.1 = .empty by assumption] at hx; exact hx⟩
  · exact ⟨h, fun _ _ _ _ hy _ _ => by rw [show a t.2.1 = .empty by assumption] at hy; exact hy⟩
  · exact ⟨h, fun _ _ _ _ _ hz _ => by rw [show a t.2.2 = .empty by assumption] at hz; exact hz⟩
  · exact ⟨Family.nonzero h, fun _ _ _ => Family.test_ok h⟩

private lemma verify_all {ts : List Triple} (h : ts.foldl (verify q a) code ≠ 0) :
    code ≠ 0 ∧ ∀ t ∈ ts, excludes q a t := by
  induction ts generalizing code with
  | nil => exact ⟨h, fun _ ht => by cases ht⟩
  | cons t ts ih =>
    obtain ⟨u, v⟩ := ih (code := verify q a code t) h
    obtain ⟨w, f⟩ := verify_ok u
    refine ⟨w, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|e
    · exact f
    · exact v _ e

def accepts (q : Shape) (g : Gate) (a : ℕ → Family) (code : ℕ) : Bool :=
  g.banned.foldl (verify q a) code != 0

theorem projects {g : Gate} (h : g.accepts q a code = true) (i j k : g.Index)
    (x y z : Word) (hx : (a i).Has x) (hy : (a j).Has y) (hz : (a k).Has z)
    (r : Reading q x y z) : g.permits i j k := by
  have u := (verify_all (q := q) (a := a) (ts := g.banned)
    (code := code) (bne_iff_ne.mp h)).2
  rcases g.exhaustive i j k with e|⟨t, ht, e⟩
  · exact e
  have v := u t ht
  simp only [orderings, List.mem_cons, List.not_mem_nil, or_false] at e
  exfalso
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact v x y z hx hy hz r
  · exact v y z x hy hz hx r.cycle
  · exact v z x y hz hx hy r.cycle.cycle
  · exact v y x z hy hx hz r.swap
  · exact v x z y hx hz hy r.swap.cycle
  · exact v z y x hz hy hx r.swap.cycle.cycle

end Gate
end Shannon.Flower.Wide.Product
