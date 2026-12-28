module

public import Shannon.FlowerBoxes

@[expose] public section

/-!
# A parity partition for mixed products

A word remembers its ordinary activations, two distinguished binary
positions, and the presence of digit 2 in a corner coordinate. That
digit is neutral for parity but may not occur in the center. Blank
words of this kind are left unused until another coordinate activates.

The two arms can be priced in different orders. Through a center the
partners have identical ordinary and distinguished activations at
each site, so any one of the stated conventions gives a signed split.
-/

namespace Shannon.Flower.Wide
namespace Parity

/-- Ordinary activity (0 absent, 1 odd, 2 even), the first and second
marks, and the flag excluding a neutral word from the center. -/
abbrev Grade := Fin 3 × Bool × Bool × Bool
abbrev Mark := Fin 3

def plain (i : Fin 3) : Grade := (i,false,false,false)
def vacant := plain 0
def first : Grade := (0,true,false,false)
def second : Grade := (0,false,true,false)
def blocked : Grade := (0,false,false,true)

def ordinary (i j : Fin 3) : Fin 3 :=
  if i = 0 then j else if j = 0 then i else if i = j then 2 else 1

def join (u v : Grade) : Grade :=
  (ordinary u.1 v.1,u.2.1 || v.2.1,u.2.2.1 || v.2.2.1,u.2.2.2 || v.2.2.2)

instance : Std.Commutative join := by
  have h : ∀ i j, ordinary i j = ordinary j i := by decide
  constructor
  intro u v
  exact Prod.ext (h _ _) (Prod.ext (Bool.or_comm _ _)
    (Prod.ext (Bool.or_comm _ _) (Bool.or_comm _ _)))

instance : Std.Associative join := by
  have h : ∀ i j k, ordinary (ordinary i j) k = ordinary i (ordinary j k) := by decide
  constructor
  intro u v w
  exact Prod.ext (h _ _ _) (Prod.ext (Bool.or_assoc _ _ _)
    (Prod.ext (Bool.or_assoc _ _ _) (Bool.or_assoc _ _ _)))

lemma join_vacant : ∀ u, join u vacant = u := by decide
lemma join_eq : ∀ u v, join u v = vacant → u = vacant ∧ v = vacant := by decide

def same (u v : Grade) : Prop := u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1
instance (u v) : Decidable (same u v) := by unfold same; infer_instance

lemma join_same {a b u v : Grade} (h : same a b) (g : same u v) :
    same (join a u) (join b v) :=
  ⟨congrArg₂ ordinary h.1 g.1,congrArg₂ Bool.or h.2.1 g.2.1,
    congrArg₂ Bool.or h.2.2 g.2.2⟩

def mark (i : ℕ) : Mark := if i = 0 then 1 else if i = 1 then 2 else 0

def activated (m : Mark) := if m = 1 then first else if m = 2 then second else plain 1

def away (m : Mark) (u : Grade) : Prop :=
  (m = 1 → u.2.1 = false) ∧ (m = 2 → u.2.2.1 = false)
instance (m u) : Decidable (away m u) := by unfold away; infer_instance

lemma join_away {m : Mark} {u v : Grade} (h : away m u) (g : away m v) :
    away m (join u v) :=
  ⟨fun e => by simp [join,h.1 e,g.1 e],fun e => by simp [join,h.2 e,g.2 e]⟩

def stamp (g : Kind) (m : Mark) (x : Fin 4) : Grade :=
  match g with
  | .bin => if x.val%2 = 0 then activated m else vacant
  | .tri => plain (Fin.ofNat 3 x.val)
  | .shell => ![vacant,plain 1,plain 1,plain 2] x
  | .corner => ![vacant,vacant,blocked,plain 1] x
  | .line => blocked

lemma stamp_away {i j : ℕ} (h : j ≠ i) (g : Kind) (x : Fin 4) :
    away (mark i) (stamp g (mark j) x) := by
  have e : mark i ≠ 0 → mark j ≠ mark i := by
    unfold mark
    split_ifs <;> simp_all
  have a : ∀ m n : Mark, (m ≠ 0 → n ≠ m) → ∀ x, away m (stamp g n x) := by
    cases g <;> decide
  exact a _ _ e x

def rel (g : Kind) (x y z : Fin 4) : Prop :=
  g.model.H (Fin.ofNat g.size x.val) (Fin.ofNat g.size y.val) (Fin.ofNat g.size z.val)

instance (g x y z) : Decidable (rel g x y z) := by unfold rel; infer_instance

lemma symmetric (g : Kind) : ∀ x y z, rel g x y z → rel g y z x ∧ rel g z x y := by
  cases g <;> decide +kernel

lemma through (g : Kind) :
    ∀ (m : Mark) x y z, stamp g m x = vacant → rel g x y z →
      same (stamp g m y) (stamp g m z) := by
  cases g <;> decide +kernel

def active (g : Grade) : Bool := g.1 != 0 || g.2.1 || g.2.2.1
def odd (g : Grade) : Bool := (g.1 == 1) ^^ g.2.1 ^^ g.2.2.1
def moved (g : Grade) : Bool := g.1 == 0 && (g.2.1 != g.2.2.1)

/-- A single mark moves a singleton into the even arm. Mode 2 gives
the separate two-position ending. -/
def left (mode : Fin 3) (g : Grade) : Bool :=
  if mode = 0 then odd g
  else if mode = 1 then odd g && !moved g
  else if g.1 = 0 then g.2.1 && !g.2.2.1 else !odd g

def arm (mode : Fin 3) (side : Bool) (g : Grade) : Prop :=
  active g = true ∧ left mode g ≠ side
instance (m s g) : Decidable (arm m s g) := by unfold arm; infer_instance

/-- Compress the two versions of a single-mark split. The possible
labels are center, unchanged odd, unchanged even, moved, and unused. -/
def label (g : Grade) : Fin 5 :=
  if active g then if moved g then 3 else if odd g then 1 else 2
  else if g.2.2.2 then 4 else 0

def labels (flag side : Bool) : List (Fin 5) :=
  if side then if flag then [2,3] else [2] else if flag then [1] else [1,3]

def mode (flag : Bool) : Fin 3 := if flag then 1 else 0

lemma label_zero : ∀ g, label g = 0 ↔ g = vacant := by decide
lemma label_same : ∀ u v, same u v → label u ≠ 4 → label v ≠ 4 → label u = label v := by
  decide +kernel

lemma arm_labels : ∀ f s g, arm (mode f) s g ↔ label g ∈ labels f s := by decide

end Parity
end Shannon.Flower.Wide
