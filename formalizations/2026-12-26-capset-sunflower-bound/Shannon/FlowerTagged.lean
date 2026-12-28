module

public import Shannon.FlowerSeeds

@[expose] public section

/-!
# Joint pivots for a shell and a binary digit

The three available factors are a shell, a compressed residual
product and a binary digit. The outer quotient can be a shell or a
signed split. A moved singleton stays out of the ordinary odd arm.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def tagged (b : Book) (k l m n u v : ℕ) (f split : Bool)
    (t : Quote) (w : Row) (c y z : Quote) :=
  let a := w 2*c + b.sun k (t*(w 0*z)) (if f then w 0*y else w 0*y+t*(w 0*c))
  if split then
    b.tri v a (b.sun l (t*(w 2*y)) (w 2*z))
      (b.sun u (b.sun m (t*(w 1*y)) (t*(w 3*z)))
        (b.sun n (w 1*z) (w 3*y+w 1*c)+t*(w 3*c)))
  else
    b.house u a (b.sun l (t*(w 1*y)) (w 1*z))
      (b.sun m (t*(w 3*z)) (w 3*y+t*(w 3*c)) + w 1*c)
      (b.sun n (t*(w 2*y)) (w 2*z))

local instance taggedBinary (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

local instance taggedShell (i j k : Fin 4) : Decidable (Seeds.H i j k) := by
  unfold Seeds.H
  infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i j : ℕ}
  {a c y z : Quote} (H : World M q)

lemma in_tagged {f : Bool} {v : List (Fin 4 × Fin 4 × Fin 5)}
    (hi : i ∉ insert j s) (hj : j ∉ s)
    (ht : (q i).kind = .bin) (hg : (q j).kind = .shell)
    (hs : Quiet s) (he : f → mark i ≠ 0)
    (hv : Plate M (H.board (insert i (insert j s))) (extend i (extend j (tag q s))) v a)
    (ok : ∀ r x y z, (x,y,label z) ∈ v → (f → r ≠ 0) → plainMarks z →
      arm (mode f) false (join (stamp .bin r x) (join (stamp .shell 0 y) z))) :
    H.Arm (insert i (insert j s)) (mode f) false a := by
  refine Paid.weaken hv ?_
  intro x hx
  rw [grade_insert hi,ht,grade_insert hj,hg]
  exact ok _ _ _ _ hx he ⟨(grade_away hs.1 _ _).1 rfl,(grade_away hs.2 _ _).2 rfl⟩

set_option maxHeartbeats 3500000 in
lemma tagged_arm (k l m n u v : ℕ) (f split : Bool) (hi : i ∉ insert j s) (hj : j ∉ s)
    (ht : (q i).kind = .bin) (hg : (q j).kind = .shell)
    (hs : Quiet s) (he : f → mark i ≠ 0) (hc : H.Center s c)
    (hy : H.Arm s (mode false) false y) (hz : H.Arm s (mode false) true z) :
    H.Arm (insert i (insert j s)) (mode f) false
      (tagged b k l m n u v f split ((q i).value 0) (q j).value c y z) := by
  have p := H.push ht (H.projection s hg)
  have e : j ≠ i := ne_of_mem_of_not_mem (Finset.mem_insert_self _ _) hi
  have a : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
  have step (d : Fin 4) (x : Word) :
      extend j (tag q s) (Function.update x i d) = extend j (tag q s) x := by
    simp only [extend,tag,Function.update_of_ne e,grade_update a]
  have tc (d) := H.take hi 0 (step 0) (H.lift hj d (H.center hc))
  have ty (d) := H.take hi 0 (step 0) (H.lift hj d (H.part hy))
  have tz (d) := H.take hi 0 (step 0) (H.lift hj d (H.part hz))
  have c' (d) := H.pass hi ht (step 1) (H.lift hj d (H.center hc))
  have y' (d) := H.pass hi ht (step 1) (H.lift hj d (H.part hy))
  have z' (d) := H.pass hi ht (step 1) (H.lift hj d (H.part hz))
  have tail := Plate.plus p (y' 0) (tc 0) (by decide +kernel)
  have g := Plate.plus p (c' 2) (Plate.sun p k (tz 0) tail (by decide +kernel))
    (by decide +kernel)
  have g' := Plate.plus p (c' 2) (Plate.sun p k (tz 0) (y' 0) (by decide +kernel))
    (by decide +kernel)
  cases split
  · have h := Plate.sun p l (ty 1) (z' 1) (by decide +kernel)
    have r := Plate.plus p (Plate.sun p m (tz 3)
      (Plate.plus p (y' 3) (tc 3) (by decide +kernel)) (by decide +kernel))
      (c' 1) (by decide +kernel)
    have t := Plate.sun p n (ty 2) (z' 2) (by decide +kernel)
    cases f
    · exact H.in_tagged hi hj ht hg hs he (Plate.house p u g h r t (by decide +kernel))
        (by decide +kernel)
    · exact H.in_tagged hi hj ht hg hs he (Plate.house p u g' h r t (by decide +kernel))
        (by decide +kernel)
  · have h := Plate.sun p l (ty 2) (z' 2) (by decide +kernel)
    have r := Plate.sun p m (ty 1) (tz 3) (by decide +kernel)
    have t := Plate.sun p n (z' 1) (Plate.plus p (y' 3) (c' 1) (by decide +kernel))
      (by decide +kernel)
    have e := Plate.sun p u r (Plate.plus p t (tc 3) (by decide +kernel)) (by decide +kernel)
    cases f
    · exact H.in_tagged hi hj ht hg hs he (Plate.tri p v g h e (by decide +kernel))
        (by decide +kernel)
    · exact H.in_tagged hi hj ht hg hs he (Plate.tri p v g' h e (by decide +kernel))
        (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
