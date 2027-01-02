module

public import F7AP.Plane

/-!
# Two rules on pairs of suffixes

Here a pair is built from right to left. The suffix exclusion rules out
separated successors, so each row can add its prices immediately.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Space
local notation "θ" => capacity4 P74

lemma plane_bound : Real.sqrt 26 ≤ θ := Real.sqrt_le_iff.mpr ⟨pos.le, Grid.right.upper⟩

/-- Prices of n constant slots and of a single mark in n slots. -/
def plain (n : ℕ) : ℝ := 26^n
def mark (n : ℕ) : ℝ := n * 26^n / 26

/-- The three required orders on a group of plane slots. W changes
from R to L, and U changes from L to R. -/
structure Slots (n : ℕ) where
  α : Type
  [space : Space α]
  width : dim α = 2 * n
  R : Set α
  L : Set α
  W : Set α
  U : Set α
  forward : Row R L W (plain n) (mark n)
  backward : Row L R W (plain n) (mark n)
  down : Row L R U (plain n) (mark n)

attribute [instance] Slots.space

namespace Slots

def one : Slots 1 where
  α := Grid.Cell
  width := rfl
  R := Grid.R
  L := Grid.L
  W := Grid.Z
  U := Grid.Z
  forward := by simpa [plain, mark] using Grid.rise
  backward := by simpa [plain, mark] using Grid.fall
  down := by simpa [plain, mark] using Grid.fall

variable {n m : ℕ}

def cat (g : Slots n) (h : Slots m) : Slots (n + m) := by
  have p : plain (n + m) = plain n * plain m := pow_add _ _ _
  have w : mark (n + m) = mark n * plain m + plain n * mark m := by
    unfold mark plain
    rw [Nat.cast_add, pow_add]
    ring
  refine ⟨g.α × h.α, ?_, g.R ×ˢ h.R, g.L ×ˢ h.L,
    (g.W ×ˢ h.L) ∪ (g.R ×ˢ h.W), (g.U ×ˢ h.R) ∪ (g.L ×ˢ h.U), ?_, ?_, ?_⟩
  · exact (congrArg₂ (· + ·) g.width h.width).trans (mul_add _ _ _).symm
  · rw [p, w]; exact g.forward.cat h.forward
  · rw [p, w]; exact g.backward.catRev h.backward
  · rw [p, w]; exact g.down.cat h.down

/-- Build a nonempty group one plane at a time. -/
def build : (n : ℕ) → Slots (n + 1)
  | 0 => one
  | i + 1 => (build i).cat one

variable (g : Slots n) {β : Type} [Space β] {X Y : Set β} {x y : ℝ}

/-- One mark pays X. Two marks pay Y. After a mark in the first
group, use the backward order for the second group. -/
def low (X Y : Set β) :=
  (g.W ×ˢ ((g.W ×ˢ Y) ∪ (g.L ×ˢ X))) ∪ (g.R ×ˢ (g.W ×ˢ X))

/-- Ordinary choices following a leading point in V. -/
def high (X Y : Set β) :=
  (g.U ×ˢ (g.R ×ˢ Y)) ∪ (g.L ×ˢ ((g.U ×ˢ Y) ∪ (g.L ×ˢ X)))

/-- The choice following a leading point in K. -/
def extra (Y : Set β) := g.R ×ˢ (g.R ×ˢ Y)

lemma low_price (a : Price X x) (b : Price Y y) (e : Apart X Y X) :
    Price (g.low X Y) (mark n * (mark n * y + plain n * x) + plain n * (mark n * x)) :=
  g.forward.run (g.forward.marked.prod a) (g.backward.run a b e)
    (e.snd.middle g.forward.same.fst)

lemma high_price (a : Price X x) (b : Price Y y) (e : Apart X Y X) :
    Price ((Grid.V ×ˢ g.high X Y) ∪ (Grid.K ×ˢ g.extra Y))
      (26 * (mark n * (plain n * y) + plain n * (mark n * y + plain n * x)) +
        11 * (plain n * (plain n * y))) :=
  Grid.select (g.down.run (g.down.run a b e) (g.down.left.prod b) (g.down.extend e))
    (g.down.left.prod (g.down.left.prod b)) (g.down.extend (g.down.extend e))

/-- If the endpoints use the low row, either type of high middle is
impossible. The first split distinguishes a first-group mark from a
second-group single mark. -/
lemma separate (e : Apart X Y X) :
    Apart (Set.univ ×ˢ g.low X Y)
      ((Grid.V ×ˢ g.high X Y) ∪ (Grid.K ×ˢ g.extra Y)) (Set.univ ×ˢ g.low X Y) := by
  -- A middle ending in R and Y is excluded by the second group alone.
  have h (S : Set g.α) : Apart (g.low X Y) (S ×ˢ (g.R ×ˢ Y)) (g.low X Y) :=
    (g.backward.extend e).snd.split
      (g.backward.same.fst.left g.backward.mix.flip.fst).snd g.backward.same.fst.snd
  refine Apart.middle (Apart.snd ((h g.U).middle ?_)) (h g.R).snd
  -- A middle starting in L is excluded at the first mark, if present.
  exact g.forward.same.fst.split g.forward.mix.fst (e.snd.middle g.forward.same.fst).snd

end Slots

/-- A pair of compatible suffix sets in n scalar coordinates. -/
def Pair (n : ℕ) (x y : ℝ) : Prop :=
  ∃ (α : Type) (_ : Space α) (X Y : Set α),
    dim α = n ∧ Price X x ∧ Price Y y ∧ Apart X Y X

namespace Pair
variable {n : ℕ} {x y : ℝ}

lemma bounds (p : Pair n x y) : (0 ≤ x ∧ x ≤ θ^n) ∧ (0 ≤ y ∧ y ≤ θ^n) := by
  obtain ⟨α, s, X, Y, rfl, a, b, _⟩ := p
  exact ⟨⟨a.nonneg, a.upper⟩, b.nonneg, b.upper⟩

/-- A single plane realizes the upper triangular rule. -/
lemma short (p : Pair n x y) : Pair (2 + n) (26 * x + y) (26 * y) := by
  obtain ⟨α, s, X, Y, rfl, a, b, e⟩ := p
  exact ⟨Grid.Cell × α, inferInstance, _, _, rfl,
    by simpa only [one_mul, add_comm] using Grid.rise.run a b e,
    Grid.left.prod b, Grid.rise.extend e⟩

/-- A free plane and two groups of 18 planes give the first row.
The second row uses the joint leading grid instead. -/
lemma long (p : Pair n x y) :
    Pair (74 + n) (θ^2 * (36 * 26^35 * x + 324 * 26^34 * y)) (26^36 * (26 * x + 47 * y)) := by
  obtain ⟨α, s, X, Y, rfl, a, b, e⟩ := p
  obtain ⟨g⟩ : Nonempty (Slots 18) := ⟨Slots.build 17⟩
  have full : Price (Set.univ : Set Plane) (θ^2) := by
    simpa [sq] using Price.field.prod Price.field
  refine ⟨Plane × g.α × g.α × α, inferInstance, _, _, ?_, ?_, ?_, g.separate e⟩
  · change 2 + (dim g.α + (dim g.α + dim α)) = _
    rw [g.width]
    omega
  · convert full.prod (g.low_price a b e) using 1
    unfold mark plain
    ring
  · convert g.high_price a b e using 1
    unfold mark plain
    ring

end Pair
end Shannon.Seven
