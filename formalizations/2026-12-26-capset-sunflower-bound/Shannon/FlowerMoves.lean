module

public import Shannon.FlowerBoxes

@[expose] public section

/-!
# Reading a box comparison

Three bits encode each digit of a box, with 4 denoting an unrestricted
coordinate. The ten-bit fields of `contacts` select the input points
and their orientations. The 23-bit fields of `gates` select supporting
forms and smaller quotients. Both tables start at the low end.
-/

namespace Shannon.Flower.Wide
open Adm.Partition

structure BoxPlan where
  kinds : List Kind
  tree : Tree
  valid : tree.check (fun i => [i]) (Boxes.reading kinds) = true

structure Move where
  plan : BoxPlan
  contacts : ℕ
  gates : ℕ

def Book.prices (b : Book) (t : ℕ) : Prices Quote :=
  ⟨(· + ·),fun i => b.sun (word 23 t i),fun i => b.tri (word 23 t i),
   fun i => b.corner (word 23 t i)⟩

def Move.price (b : Book) (a : Move) :=
  a.plan.tree.run (b.prices a.gates) (Boxes.cell b a.plan.kinds a.contacts)

namespace Panel
variable {b : Book} (M : Panel b)

lemma tree (t : ℕ) (a : Tree) {q : ℕ → Quote} {v : ℕ → ℝ} (h : ∀ i, M.L (q i) (v i)) :
    M.L (a.run (b.prices t) q) (a.run (exactPrices M.V) v) := by
  induction a with
  | leaf i => exact h i
  | pair k j _ _ x y =>
    cases k
    · exact M.plus x y
    · exact M.sun (word 23 t j) x y
  | tri j _ _ _ x y z => exact M.tri (word 23 t j) x y z
  | quad j _ _ _ _ x y z w => exact M.corner (word 23 t j) x y z w

theorem move (a : Move) : M.L (Move.price b a) 1 :=
  (M.tree a.gates a.plan.tree (Boxes.prices M a.plan.kinds a.contacts)).mono
    (Boxes.bound M a.plan.kinds a.contacts a.plan.tree a.plan.valid)

end Panel
end Shannon.Flower.Wide
