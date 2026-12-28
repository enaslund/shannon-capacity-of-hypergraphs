module

public import Shannon.FlowerCovers

@[expose] public section

/-!
# Reading the next coordinate

Keep the current ordinary and moved arms simultaneously. These arms
need not be priced by the same tree. A gate only checks its projected
letters and the membership of the result in the requested arm.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition

def residual (i j k : Fin 5) : Prop :=
  i = 4 ∨ j = 4 ∨ k = 4 ∨ ((i = 0 → j = k) ∧ (j = 0 → k = i) ∧ (k = 0 → i = j))

instance (i j k) : Decidable (residual i j k) := by unfold residual; infer_instance

def tag (q : Table) (s : Area) (x : Word) := label (grade q s x)
def extend {ι : Type} (i : ℕ) (π : Word → ι) (x : Word) := (x i,π x)
def pin {ι : Type} (d : Fin 4) (l : List ι) := l.map (d,·)

def phase (g : Kind) (i : ℕ) : Mark := if g = .bin then mark i else 0
lemma stamp_phase (g : Kind) (i : ℕ) (x : Fin 4) :
    stamp g (mark i) x = stamp g (phase g i) x := by cases g <;> rfl

def Quiet (s : Area) := 0 ∉ s ∧ 1 ∉ s
def plainMarks (t : Grade) : Prop := t.2.1 = false ∧ t.2.2.1 = false

instance (t) : Decidable (plainMarks t) := by unfold plainMarks; infer_instance

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {i : ℕ} {a : Quote} {g : Kind}
  {ι : Type} {π : Word → ι} {R : Weak ι} {l : List ι}
  (H : World M q)

def Center (s : Area) (a : Quote) := Paid M (H.board s) (fun x => grade q s x = vacant) a

def Arm (s : Area) (m : Mark) (d : Bool) (a : Quote) :=
  Paid M (H.board s) (fun x => arm m d (grade q s x)) a

lemma center {c : Quote} (h : H.Center s c) : Plate M (H.board s) (tag q s) [0] c :=
  Paid.weaken h fun _ e => List.mem_singleton.mpr ((label_zero _).mpr e)

lemma part {f d : Bool} (h : H.Arm s (mode f) d a) :
    Plate M (H.board s) (tag q s) (labels f d) a :=
  Paid.weaken h fun _ => (arm_labels _ _ _).mp

lemma reduce (s : Area) : Projects (H.board s) residual (tag q s) := by
  intro x y z h
  by_cases a : tag q s x = 4
  · exact .inl a
  by_cases c : tag q s y = 4
  · exact .inr (.inl c)
  by_cases d : tag q s z = 4
  · exact .inr (.inr (.inl d))
  exact .inr (.inr (.inr
    ⟨fun e => label_same _ _ (H.related h ((label_zero _).mp e)) c d,
     fun e => label_same _ _ (H.related (H.rot h) ((label_zero _).mp e)) d a,
     fun e => label_same _ _ (H.related (H.rot (H.rot h)) ((label_zero _).mp e)) a c⟩))

lemma push (hg : (q i).kind = g) (p : Projects (H.board s) R π) :
    Projects (H.board (insert i s)) (together (rel g) R) (extend i π) := by
  subst g
  exact fun x y z h => ⟨h i (Finset.mem_insert_self _ _),
    p _ _ _ (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩

lemma projection (s : Area) (hg : (q i).kind = g) :
    Projects (H.board (insert i s)) (together (rel g) residual) (extend i (tag q s)) :=
  H.push hg (H.reduce s)

lemma take (hi : i ∉ s) (d : Fin 4) (he : ∀ x, π (Function.update x i d) = π x)
    (h : Plate M (H.board s) π l a) :
    Plate M (H.board (insert i s)) (extend i π) (pin d l) ((q i).value d * a) :=
  H.put hi h fun x e => List.mem_map.mpr ⟨_,e,by simp only [extend,Function.update_self,he]⟩

lemma lift (hi : i ∉ s) (d : Fin 4) {v : List (Fin 5)}
    (h : Plate M (H.board s) (tag q s) v a) :
    Plate M (H.board (insert i s)) (extend i (tag q s)) (pin d v) ((q i).value d * a) :=
  H.take hi d (fun _ => congrArg label (grade_update hi _ _ _)) h

lemma stay (hi : i ∉ s) (hb : (q i).kind = .bin) {v : List (Fin 5)}
    (h : Plate M (H.board s) (tag q s) v a) :
    Plate M (H.board (insert i s)) (extend i (tag q s)) (pin 1 v) a :=
  H.keep hi hb h fun x e => List.mem_map.mpr ⟨_,e,by
    simp only [extend,Function.update_self,tag,grade_update hi]⟩

lemma accept {v : List (Fin 4 × Fin 5)} {m t : Mark} {d : Bool}
    (hi : i ∉ s) (hg : (q i).kind = g) (hm : phase g i = m)
    (h : Plate M (H.board (insert i s)) (extend i (tag q s)) v a)
    (ok : ∀ j u, (j,label u) ∈ v → away m u → arm t d (join (stamp g m j) u)) :
    H.Arm (insert i s) t d a := by
  refine Paid.weaken h ?_
  intro x hx
  rw [grade_insert hi,hg,stamp_phase,hm]
  apply ok _ _ hx
  subst m
  unfold phase
  split
  · exact grade_away hi _ _
  · exact (by decide : ∀ u, away 0 u) _

lemma accept_quiet {v : List (Fin 4 × Fin 5)} {m t : Mark} {d : Bool}
    (hi : i ∉ s) (hg : (q i).kind = g) (hm : phase g i = m) (hs : Quiet s)
    (h : Plate M (H.board (insert i s)) (extend i (tag q s)) v a)
    (ok : ∀ j u, (j,label u) ∈ v → plainMarks u → arm t d (join (stamp g m j) u)) :
    H.Arm (insert i s) t d a := by
  refine Paid.weaken h ?_
  intro x hx
  rw [grade_insert hi,hg,stamp_phase,hm]
  exact ok _ _ hx ⟨(grade_away hs.1 _ _).1 rfl,(grade_away hs.2 _ _).2 rfl⟩

lemma to_center (hi : i ∉ s) (e : stamp (q i).kind (mark i) 0 = vacant)
    (h : H.Center s a) : H.Center (insert i s) ((q i).value 0 * a) := by
  refine H.put hi h ?_
  intro x hx
  rw [grade_insert hi,grade_update hi,Function.update_self,e,hx,join_vacant]

lemma stay_center (hi : i ∉ s) (hb : (q i).kind = .bin)
    (h : H.Center s a) : H.Center (insert i s) a := by
  refine H.keep hi hb h ?_
  intro x hx
  rw [grade_insert hi,grade_update hi,Function.update_self,hb,hx,join_vacant]
  rfl

lemma corner_center (hi : i ∉ s) (hg : (q i).kind = .corner)
    (h : H.Center s a) :
    H.Center (insert i s) ((q i).value 0 * a + (q i).value 1 * a) := by
  have p := H.projection s hg
  have k := Plate.plus p (H.lift hi 0 (H.center h)) (H.lift hi 1 (H.center h))
    (by decide +kernel)
  refine Paid.weaken k ?_
  intro x hx
  rw [grade_insert hi,hg,stamp_phase]
  exact (by decide : ∀ j u, (j,label u) ∈ pin 0 [0] ++ pin 1 [0] →
    join (stamp .corner 0 j) u = vacant) _ _ hx

end World
end Shannon.Flower.Wide.Parity
