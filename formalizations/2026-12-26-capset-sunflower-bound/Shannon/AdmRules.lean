module

public import Shannon.AdmBlocks
public import Shannon.AdmProducts
public import Shannon.AdmSlopeTree

@[expose] public section

/-!
# Checked quotient rules

A rule stores a quotient tree and a proof that it is compatible with
the specified product. Occurrences of a rule can share this proof even
when they use different contacts or supports.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit

def signedCheck (u : Tree) :=
  u.quick (rectangles 3 signedLabels) (together (Ak 2) (together (Ak 2) (Ak 2)))

def evenCheck (u : Tree) :=
  u.quick (rectangles 4 signedLabels) (together evenRel (together (Ak 2) (Ak 2)))

inductive Rule where
  | empty
  | signedSmall (u : Tree) (h : signedSmallCheck u = true)
  | signed (u : Tree) (h : signedCheck u = true)
  | evenSmall (u : Tree) (h : evenSmallCheck u = true)
  | even (u : Tree) (h : evenCheck u = true)
  | triple (u : Tree) (h : tripleCheck u = true)
  | mixed (u : Tree) (h : mixedCheck u = true)
  | double (u : Tree) (h : doubleCheck u = true)
  | slope (u : Tree) (h : slopeCheck u = true)

structure Catalog where
  contacts : EvenTable
  rules : List Rule
  merge : List (ℕ × Tree)

def Table.slopes (t : Table) (g : ℕ → ℕ) : SlopeBank Term :=
  ⟨t.sign ∘ g,fun i => (t.get (g i)).slope⟩

/-- Arguments 1 to 3 choose auxiliaries, argument 4 sets the order of
the signed output, and the remaining arguments label the gates. -/
def rule (s : Book) (a : EvenTable) (t : Table) (r : ℕ → ℕ) : Rule → Entry
  | .empty => empty
  | .signedSmall u _ =>
    .form (choose (signedGate (t.bank fun i => r (i+5)) (branch (s.aux (r 1))) u) (r 4))
  | .signed u _ =>
    .form (choose (signedGate (t.bank fun i => r (i+5))
      (signedSide (s.aux (r 1)) (s.aux (r 2))) u) (r 4))
  | .evenSmall u _ =>
    .even (evenGate (t.bank fun i => r (i+5)) (branch (s.aux (r 1))) u)
  | .even u _ =>
    .even (evenGate (t.bank fun i => r (i+5))
      (signedSide (s.aux (r 1)) (s.aux (r 2))) u)
  | .triple u _ =>
    .even (evenGate (t.bank fun i => r (i+5))
      (gridSide (branch (s.aux (r 1))) (signedSide (s.aux (r 2)) (s.aux (r 3)))) u)
  | .mixed u _ =>
    .even (evenGate (t.bank fun i => r (i+5))
      (gridSide (branch (s.aux (r 2))) (evenSide (s.four a (r 1)).1)) u)
  | .double u _ =>
    .even (evenGate (t.bank fun i => r (i+5)) (evenSide (s.four a (r 1)).1) u)
  | .slope u _ =>
    .edge (slopeGate (t.slopes fun i => r (i+5)) (s.offer (r 1)).1 (s.offer (r 1)).2 u)

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family} {d : PlusFamily}
  {w : World} {t : Table} {a : EvenTable}

lemma Live.rule (h : Live V s y f) (l : h.Corners a d) (g : t.Safe V y w)
    (r : ℕ → ℕ) (q : Rule) : Right V y w (rule s a t r q) := by
  have b := h.box
  have u := (h.aux (r 1)).fiber
  have v := signedFiber (h.aux (r 1)) (h.aux (r 2))
  have m := evenFiber (h.even l (r 1)).1
  have k := g.bank fun i => r (i+5)
  cases q with
  | empty => exact empty_ok
  | signedSmall _ e => exact (u.signed b k (Tree.checked _ _ e)).choose _
  | signed _ e => exact (v.signed b k (Tree.checked _ _ e)).choose _
  | evenSmall _ e => exact u.major b k (Tree.checked _ _ e)
  | even _ e => exact v.major b k (Tree.checked _ _ e)
  | triple _ e =>
    exact (u.cross b (signedFiber (h.aux (r 2)) (h.aux (r 3)))).major b k (Tree.checked _ _ e)
  | mixed _ e => exact ((h.aux (r 2)).fiber.cross b m).major b k (Tree.checked _ _ e)
  | double _ e => exact m.major b k (Tree.checked _ _ e)
  | slope _ e =>
    have hb : SlopeBank.Valid V y (t.slopes fun i => r (i+5)) :=
      ⟨fun _ => g.sign _,fun _ => (g.get _).slope⟩
    exact slopeGate_ok b hb (h.offer _) e

end Shannon.Adm.Partition
