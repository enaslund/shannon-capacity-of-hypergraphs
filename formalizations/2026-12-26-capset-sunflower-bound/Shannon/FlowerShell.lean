module

public import Shannon.FlowerSigned

@[expose] public section

/-!
# Interleaving six-site factors

A six-site shell may be the initial factor or a later pivot, even
when a second shell has already been read. We use two different
partitions of the odd arm and two smaller trees on unmarked arms.
The unmarked trees are also useful on their own.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def shellOdd (b : Book) (k l : ℕ) (w : Row) (c y z a : Quote) :=
  b.tri l (w 2*c+w 0*a) (w 2*z) (b.sun k (w 1*z) (w 1*c+w 3*y))

def shellFold (b : Book) (k l : ℕ) (d : Bool) (w : Row) (c y z a : Quote) :=
  let r := fun u => b.sun k (w 1*u) (w 2*u)
  if d then b.corner l (w 3*c) (w 0*a) (w 3*z) (r y)
  else b.tri l (r c+w 0*a) (r z) (w 3*y)

def shellPlain (b : Book) (k l : ℕ) (d : Bool) (w : Row) (c y z : Quote) :=
  if d then b.house l (w 0*z) (w 1*y) (w 2*y) (b.sun k (w 3*z) (w 3*c))
  else b.house l (w 2*c+w 0*y) (w 1*z) (w 3*y+w 1*c) (w 2*z)

local instance outerBinary (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

local instance outerShell (i j k : Fin 4) : Decidable (Seeds.H i j k) := by
  unfold Seeds.H
  infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i : ℕ}
  {c y z a : Quote} {f d : Bool} (H : World M q)

lemma shellOdd_arm (k l : ℕ) (hi : i ∉ s) (hg : (q i).kind = .shell)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) (h : H.Arm s (mode f) false a) :
    H.Arm (insert i s) (mode f) false (shellOdd b k l (q i).value c y z a) := by
  have p := H.projection s hg
  have u := H.lift hi 2 (H.center hc)
  have r := H.lift hi 0 (H.part h)
  have e := H.lift hi 1 (H.part hz)
  have t := H.lift hi 1 (H.center hc)
  have g := H.lift hi 3 (H.part hy)
  exact H.accept (m := 0) hi hg rfl (Plate.tri p l
    (Plate.plus p u r (by cases f <;> decide +kernel)) (H.lift hi 2 (H.part hz))
    (Plate.sun p k e (Plate.plus p t g (by decide +kernel)) (by decide +kernel))
    (by cases f <;> decide +kernel)) (by cases f <;> decide +kernel)

lemma shellFold_arm (k l : ℕ) (hi : i ∉ s) (hg : (q i).kind = .shell)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) (h : H.Arm s (mode f) d a) :
    H.Arm (insert i s) (mode f) d (shellFold b k l d (q i).value c y z a) := by
  have p := H.projection s hg
  have r := H.lift hi 0 (H.part h)
  cases d
  · have a₀ := Plate.sun p k (H.lift hi 1 (H.center hc)) (H.lift hi 2 (H.center hc))
      (by decide +kernel)
    have z₀ := Plate.sun p k (H.lift hi 1 (H.part hz)) (H.lift hi 2 (H.part hz))
      (by decide +kernel)
    exact H.accept (m := 0) hi hg rfl (Plate.tri p l
      (Plate.plus p a₀ r (by cases f <;> decide +kernel)) z₀ (H.lift hi 3 (H.part hy))
      (by cases f <;> decide +kernel)) (by cases f <;> decide +kernel)
  · have y₀ := Plate.sun p k (H.lift hi 1 (H.part hy)) (H.lift hi 2 (H.part hy))
      (by decide +kernel)
    exact H.accept (m := 0) hi hg rfl (Plate.corner p l
      (H.lift hi 3 (H.center hc)) r (H.lift hi 3 (H.part hz)) y₀
      (by cases f <;> decide +kernel)) (by cases f <;> decide +kernel)

lemma shellPlain_arm (k l : ℕ) (d : Bool) (hi : i ∉ s) (hg : (q i).kind = .shell)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) :
    H.Arm (insert i s) (mode false) d (shellPlain b k l d (q i).value c y z) := by
  have p := H.projection s hg
  have u (j) := H.lift hi j (H.center hc)
  have r (j) := H.lift hi j (H.part hy)
  have t (j) := H.lift hi j (H.part hz)
  cases d
  · exact H.accept (m := 0) hi hg rfl (Plate.house p l
      (Plate.plus p (u 2) (r 0) (by decide +kernel)) (t 1)
      (Plate.plus p (r 3) (u 1) (by decide +kernel)) (t 2)
      (by decide +kernel)) (by decide +kernel)
  · exact H.accept (m := 0) hi hg rfl (Plate.house p l (t 0) (r 1) (r 2)
      (Plate.sun p k (t 3) (u 3) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
