module

public import Shannon.FlowerSigned

@[expose] public section

/-!
# Starting a parity reading

Both a signed letter and a shell can be used as a starting factor.
In the latter case there are also special readings with one, or
two, immediate binary tags.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def start (b : Book) (k : ℕ) (g : Kind) (d : Bool) (w : Row) :=
  if g = .tri then if d then w 2 else w 1
  else if d then w 3 else b.sun k (w 1) (w 2)

def once (b : Book) (k l : ℕ) (f d : Bool) (t : Quote) (w : Row) :=
  if d then
    b.sun l (b.sun k (t*w 1) (t*w 2)) (if f then t*w 0+w 3 else w 3)
  else b.sun l (w 1+t*w 3) (if f then w 2 else t*w 0+w 2)

local instance seedBinary (i j k : Fin 2) : Decidable (S2 i j k) := by
  unfold S2
  infer_instance

lemma grade_one (q : Table) (x : Word) (i : ℕ) :
    grade q {i} x = stamp (q i).kind (mark i) (x i) := by
  change grade q (insert i ∅) x = _
  rw [grade_insert (Finset.notMem_empty _),grade_empty,join_vacant]

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i j : ℕ}
  {a : Quote} {g : Kind} {ι : Type} {π : Word → ι} {l : List ι} (H : World M q)

lemma pass (hi : i ∉ s) (hb : (q i).kind = .bin)
    (he : ∀ x, π (Function.update x i 1) = π x) (h : Plate M (H.board s) π l a) :
    Plate M (H.board (insert i s)) (extend i π) (pin 1 l) a :=
  H.keep hi hb h fun x e => List.mem_map.mpr ⟨_,e,by simp only [extend,Function.update_self,he]⟩

lemma site (hg : (q i).kind = g) :
    Projects (H.board {i}) (rel g) (fun x => x i) := by
  subst g
  exact fun _ _ _ h => h i (Finset.mem_singleton_self _)

lemma single (i : ℕ) (d : Fin 4) :
    Plate M (H.board {i}) (fun x => x i) [d] ((q i).value d) :=
  ⟨_,Can.point (x := fun _ => d) (List.mem_singleton.mpr rfl)
    (H.letter i d).nonneg (by simp [board]),H.letter i d⟩

lemma site_center (e : stamp (q i).kind (mark i) 0 = vacant) :
    H.Center {i} ((q i).value 0) := by
  refine Paid.weaken (H.single i 0) ?_
  intro x hx
  have h : x i = 0 := List.mem_singleton.mp hx
  rw [grade_one,h,e]

lemma site_arm {v : List (Fin 4)} {d : Bool}
    (hg : (q i).kind = g) (h : Plate M (H.board {i}) (fun x => x i) v a)
    (ok : ∀ j ∈ v, arm 0 d (stamp g 0 j)) (he : phase g i = 0) :
    H.Arm {i} (mode false) d a := by
  refine Paid.weaken h ?_
  intro x hx
  rw [grade_one,hg,stamp_phase,he]
  exact ok _ hx

lemma start_arm (k : ℕ) (d : Bool) (hg : (q i).kind = .tri ∨ (q i).kind = .shell) :
    H.Arm {i} (mode false) d (start b k (q i).kind d (q i).value) := by
  rcases hg with hg|hg <;> rw [hg] <;> cases d
  · exact H.site_arm hg (H.single i 1) (by decide) rfl
  · exact H.site_arm hg (H.single i 2) (by decide) rfl
  · exact H.site_arm hg (Plate.sun (H.site hg) k (H.single i 1) (H.single i 2)
      (by decide +kernel)) (by decide) rfl
  · exact H.site_arm hg (H.single i 3) (by decide) rfl

lemma one_tag {v : List (Fin 4 × Fin 4)} {d f : Bool}
    (hi : i ∉ ({j} : Area)) (hb : (q i).kind = .bin) (hg : (q j).kind = .shell)
    (he : f → mark i ≠ 0)
    (h : Plate M (H.board (insert i {j})) (extend i (fun x => x j)) v a)
    (ok : ∀ r x y, (x,y) ∈ v → (f → r ≠ 0) →
      arm (mode f) d (join (stamp .bin r x) (stamp .shell 0 y))) :
    H.Arm (insert i {j}) (mode f) d a := by
  refine Paid.weaken h ?_
  intro x hx
  rw [grade_insert hi,hb,grade_one,hg]
  exact ok _ _ _ hx he

lemma once_arm (k l : ℕ) (f d : Bool) (hi : i ∉ ({j} : Area)) (hb : (q i).kind = .bin)
    (hg : (q j).kind = .shell) (he : f → mark i ≠ 0) :
    H.Arm (insert i {j}) (mode f) d (once b k l f d ((q i).value 0) (q j).value) := by
  have p := H.push hb (H.site hg)
  have ne : j ≠ i := ne_of_mem_of_not_mem (Finset.mem_singleton_self _) hi
  have u (r) := H.take hi 0 (fun _ => Function.update_of_ne ne _ _) (H.single j r)
  have v (r) := H.pass hi hb (fun _ => Function.update_of_ne ne _ _) (H.single j r)
  cases d
  · have w := Plate.plus p (v 1) (u 3) (by decide +kernel)
    cases f
    · exact H.one_tag hi hb hg he (Plate.sun p l w
        (Plate.plus p (u 0) (v 2) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    · exact H.one_tag hi hb hg he (Plate.sun p l w (v 2) (by decide +kernel)) (by decide +kernel)
  · have w := Plate.sun p k (u 1) (u 2) (by decide +kernel)
    cases f
    · exact H.one_tag hi hb hg he (Plate.sun p l w (v 3) (by decide +kernel)) (by decide +kernel)
    · exact H.one_tag hi hb hg he (Plate.sun p l w
        (Plate.plus p (u 0) (v 3) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

end World
end Shannon.Flower.Wide.Parity
