module

public import Shannon.FlowerStep

@[expose] public section

/-!
# Binary pivots and the two-mark ending

A binary digit either activates with its first weight or leaves the
previous arm unchanged. If this activation is the single marked one,
its product with the center goes into the other arm. For the paired
ending we insert the two distinguished digits in opposite orders.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def shift (f : Bool) (m : Mark) := f && m != 0
def before (f : Bool) (m : Mark) := f && m == 0

def binary (b : Book) (k : ℕ) (f d : Bool) (m : Mark) (t c y z : Quote) :=
  b.sun k (t*y) (if d == shift f m then t*c+z else z)

def pair (b : Book) (k : ℕ) (t c y z : Quote) :=
  b.sun k (t*y) (t*c+z)

local instance reading (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i : ℕ}
  {c y z : Quote} {f d : Bool} {m : Mark} (H : World M q)

lemma binary_arm (k : ℕ) (hi : i ∉ s) (hg : (q i).kind = .bin) (hm : mark i = m)
    (he : shift f m → Quiet s) (hc : H.Center s c)
    (hy : H.Arm s (mode false) (!d) y) (hz : H.Arm s (mode (before f m)) d z) :
    H.Arm (insert i s) (mode f) d (binary b k f d m ((q i).value 0) c y z) := by
  have p := H.projection s hg
  have a := H.lift hi 0 (H.center hc)
  have l := H.lift hi 0 (H.part hy)
  have r := H.stay hi hg (H.part hz)
  have e : phase .bin i = m := hm
  cases h : shift f m <;> cases d
  · unfold binary
    rw [h]
    exact H.accept hi hg e (Plate.sun p k l
      (Plate.plus p a r (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel)
  · unfold binary
    rw [h]
    exact H.accept hi hg e (Plate.sun p k l r
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel)
  · unfold binary
    rw [h]
    exact H.accept_quiet hi hg e (he h) (Plate.sun p k l r
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel)
  · unfold binary
    rw [h]
    exact H.accept_quiet hi hg e (he h) (Plate.sun p k l
      (Plate.plus p a r (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel))
      (by cases f <;> fin_cases m <;> first | contradiction | decide +kernel)

lemma paired_left (k : ℕ) (hi : 0 ∉ s) (hg : (q 0).kind = .bin)
    (hc : H.Center s c) (hy : H.Arm s (mode true) false y)
    (hz : H.Arm s (mode false) true z) :
    H.Arm (insert 0 s) 2 false (pair b k ((q 0).value 0) c y z) := by
  have p := H.projection s hg
  exact H.accept (m := 1) hi hg rfl (Plate.sun p k (H.lift hi 0 (H.part hy))
    (Plate.plus p (H.lift hi 0 (H.center hc)) (H.stay hi hg (H.part hz))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

lemma paired_right (k : ℕ) (hi : 1 ∉ s) (hg : (q 1).kind = .bin)
    (hc : H.Center s c) (hy : H.Arm s (mode true) true y)
    (hz : H.Arm s (mode true) false z) :
    H.Arm (insert 1 s) 2 true (pair b k ((q 1).value 0) c y z) := by
  have p := H.projection s hg
  exact H.accept (m := 2) hi hg rfl (Plate.sun p k (H.lift hi 0 (H.part hy))
    (Plate.plus p (H.lift hi 0 (H.center hc)) (H.stay hi hg (H.part hz))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
