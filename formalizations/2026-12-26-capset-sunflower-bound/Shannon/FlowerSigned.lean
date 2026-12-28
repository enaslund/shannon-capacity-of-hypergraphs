module

public import Shannon.FlowerStep

@[expose] public section

/-!
# Signed and corner pivots

The ordinary arms of the residual product are available along with
one selected arm in the current convention. In the corner pivot
the two interchangeable origin letters can be used in either order.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

abbrev Row := Fin 4 → Quote

def triple (b : Book) (k : ℕ) (d : Bool) (w : Row) (c y z a : Quote) :=
  if d then b.corner k (w 0*a) (w 2*c) (w 2*z) (w 1*y)
  else b.tri k (w 0*a+w 1*c) (w 1*z) (w 2*y)

def quad (b : Book) (k : ℕ) (d swap : Bool) (w : Row) (c y z a : Quote) :=
  let x := if swap then 1 else (0 : Fin 4)
  let t := if swap then 0 else (1 : Fin 4)
  b.corner k (w x*a) (if d then w t*a else w t*a+w 3*c)
    (w 2*a) (w 3*(if d then y else z))

/-- Two further trees on the even arm. -/
def extra (b : Book) (k l : ℕ) (second : Bool) (w : Row) (c y z : Quote) :=
  if second then b.tri l (w 2*c) (b.sun k (w 2*z) (w 0*z)) (w 1*y)
  else b.tri l (w 0*z) (w 1*y) (b.sun k (w 2*z) (w 2*c))

local instance signedBinary (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i : ℕ}
  {c y z a : Quote} {f d : Bool} (H : World M q)

lemma triple_arm (k : ℕ) (hi : i ∉ s) (hg : (q i).kind = .tri)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) (h : H.Arm s (mode f) d a) :
    H.Arm (insert i s) (mode f) d (triple b k d (q i).value c y z a) := by
  have p := H.projection s hg
  have r := H.lift hi 0 (H.part h)
  cases d
  · exact H.accept (m := 0) hi hg rfl (Plate.tri p k
      (Plate.plus p r (H.lift hi 1 (H.center hc)) (by cases f <;> decide +kernel))
      (H.lift hi 1 (H.part hz)) (H.lift hi 2 (H.part hy))
      (by cases f <;> decide +kernel)) (by cases f <;> decide +kernel)
  · exact H.accept (m := 0) hi hg rfl (Plate.corner p k r (H.lift hi 2 (H.center hc))
      (H.lift hi 2 (H.part hz)) (H.lift hi 1 (H.part hy))
      (by cases f <;> decide +kernel)) (by cases f <;> decide +kernel)

lemma quad_arm (k : ℕ) (swap : Bool) (hi : i ∉ s) (hg : (q i).kind = .corner)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) (h : H.Arm s (mode f) d a) :
    H.Arm (insert i s) (mode f) d (quad b k d swap (q i).value c y z a) := by
  have p := H.projection s hg
  have r (j) := H.lift hi j (H.part h)
  cases d
  · exact H.accept (m := 0) hi hg rfl (Plate.corner p k (r (if swap then 1 else 0))
      (Plate.plus p (r (if swap then 0 else 1)) (H.lift hi 3 (H.center hc))
        (by cases f <;> cases swap <;> decide +kernel))
      (r 2) (H.lift hi 3 (H.part hz))
      (by cases f <;> cases swap <;> decide +kernel))
      (by cases f <;> cases swap <;> decide +kernel)
  · exact H.accept (m := 0) hi hg rfl (Plate.corner p k (r (if swap then 1 else 0))
      (r (if swap then 0 else 1)) (r 2) (H.lift hi 3 (H.part hy))
      (by cases f <;> cases swap <;> decide +kernel))
      (by cases f <;> cases swap <;> decide +kernel)

lemma extra_arm (k l : ℕ) (second : Bool) (hi : i ∉ s) (hg : (q i).kind = .tri)
    (hc : H.Center s c) (hy : H.Arm s (mode false) false y)
    (hz : H.Arm s (mode false) true z) :
    H.Arm (insert i s) (mode false) true (extra b k l second (q i).value c y z) := by
  have p := H.projection s hg
  have a := H.lift hi 2 (H.center hc)
  have t := H.lift hi 0 (H.part hz)
  have r := H.lift hi 1 (H.part hy)
  have u := H.lift hi 2 (H.part hz)
  cases second
  · exact H.accept (m := 0) hi hg rfl (Plate.tri p l t r
      (Plate.sun p k u a (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  · exact H.accept (m := 0) hi hg rfl (Plate.tri p l a
      (Plate.sun p k u t (by decide +kernel)) r (by decide +kernel)) (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
