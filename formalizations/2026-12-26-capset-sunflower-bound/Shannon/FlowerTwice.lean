module

public import Shannon.FlowerSeeds

@[expose] public section

/-! # Two binary tags attached to one shell -/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def twice (b : Book) (k l m n : ℕ) (f d : Bool) (t r : Quote) (w : Row) :=
  if d then
    let x := r*w 1 + t*(r*w 3)
    let y := t*(r*w 0) + r*w 2
    let u := b.sun l (b.sun k (t*w 1) (t*w 2)) (w 3)
    b.sun n (b.sun m x y) (if f then r*w 0+u else u)
  else
    let x := b.sun l (b.sun k (t*(r*w 1)) (t*(r*w 2))) (t*w 3)
    let y := b.sun m (w 1 + r*w 3) (if f then w 2 else r*w 0+w 2)
    b.sun n x (t*w 0+y)

local instance twoTagBinary (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {i j h : ℕ}
  {f d : Bool} {a : Quote} (H : World M q)

lemma two_tags {v : List (Fin 4 × Fin 4 × Fin 4)}
    (hi : i ∉ insert j ({h} : Area)) (hj : j ∉ ({h} : Area))
    (ht : (q i).kind = .bin) (hr : (q j).kind = .bin) (hg : (q h).kind = .shell)
    (ho : mark i = 0) (he : f → mark j ≠ 0)
    (hv : Plate M (H.board (insert i (insert j {h}))) (extend i (extend j (fun x => x h))) v a)
    (ok : ∀ r x y z, (x,y,z) ∈ v → (f → r ≠ 0) →
      arm (mode f) d (join (stamp .bin 0 x) (join (stamp .bin r y) (stamp .shell 0 z)))) :
    H.Arm (insert i (insert j {h})) (mode f) d a := by
  refine Paid.weaken hv ?_
  intro x hx
  rw [grade_insert hi,ht,ho,grade_insert hj,hr,grade_one,hg]
  exact ok _ _ _ _ hx he

lemma twice_arm (k l m n : ℕ) (f d : Bool)
    (hi : i ∉ insert j ({h} : Area)) (hj : j ∉ ({h} : Area))
    (ht : (q i).kind = .bin) (hr : (q j).kind = .bin) (hg : (q h).kind = .shell)
    (ho : mark i = 0) (he : f → mark j ≠ 0) :
    H.Arm (insert i (insert j {h})) (mode f) d
      (twice b k l m n f d ((q i).value 0) ((q j).value 0) (q h).value) := by
  have p := H.push ht (H.push hr (H.site hg))
  have a : h ≠ j := ne_of_mem_of_not_mem (Finset.mem_singleton_self _) hj
  have e : j ≠ i := ne_of_mem_of_not_mem (Finset.mem_insert_self _ _) hi
  have o : h ≠ i := ne_of_mem_of_not_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hi
  have g (j) := H.take hj 0 (fun _ => Function.update_of_ne a _ _) (H.single h j)
  have u (j) := H.pass hj hr (fun _ => Function.update_of_ne a _ _) (H.single h j)
  have step (d : Fin 4) (x : Word) : extend j (fun y => y h) (Function.update x i d) =
      extend j (fun y => y h) x := by
    simp only [extend,Function.update_of_ne e,Function.update_of_ne o]
  have tr (v) := H.take hi 0 (step 0) (g v)
  have r (v) := H.pass hi ht (step 1) (g v)
  have t (v) := H.take hi 0 (step 0) (u v)
  have w (v) := H.pass hi ht (step 1) (u v)
  cases d
  · have x := Plate.sun p l (Plate.sun p k (tr 1) (tr 2) (by decide +kernel))
      (t 3) (by decide +kernel)
    have y := Plate.plus p (w 1) (r 3) (by decide +kernel)
    cases f
    · have z := Plate.sun p m y (Plate.plus p (r 0) (w 2) (by decide +kernel))
        (by decide +kernel)
      exact H.two_tags hi hj ht hr hg ho he (Plate.sun p n x
        (Plate.plus p (t 0) z (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    · have z := Plate.sun p m y (w 2) (by decide +kernel)
      exact H.two_tags hi hj ht hr hg ho he (Plate.sun p n x
        (Plate.plus p (t 0) z (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  · have x := Plate.plus p (r 1) (tr 3) (by decide +kernel)
    have y := Plate.plus p (tr 0) (r 2) (by decide +kernel)
    have z := Plate.sun p l (Plate.sun p k (t 1) (t 2) (by decide +kernel))
      (w 3) (by decide +kernel)
    have xy := Plate.sun p m x y (by decide +kernel)
    cases f
    · exact H.two_tags hi hj ht hr hg ho he (Plate.sun p n xy z (by decide +kernel))
        (by decide +kernel)
    · exact H.two_tags hi hj ht hr hg ho he (Plate.sun p n xy
        (Plate.plus p (r 0) z (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
