module

public import Shannon.ProjectivePoints

@[expose] public section

/-!
# A signed split of projected flags

A pair of independent binary vectors (x,y) represents a line inside a
plane. Its two possible successors are y and x+y. In the space with two
distinguished bits we exclude the lower point (1,0,0). The four central
pairs lie in the distinguished plane. Each arm projects along one of
the two remaining directions, keeping a separate point system for
flags whose lower point is that direction.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev Label (E : Type) := E × E

variable {E D : Type} [AddCommGroup E] [AddCommGroup D]
  {u v w : Label E}

def distinct (u : Label E) := u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.2 ≠ u.1

def follows (u : Label E) (x : E) := x = u.2 ∨ x = u.1+u.2

def cycle (u v w : Label E) := follows u v.1 ∧ follows v w.1 ∧ follows w u.1

def link (u v w : Label E) :=
  (u.1 = v.1 ∧ u.1 = w.1 ∧ (u.2+v.2+w.2 = 0 ∨ u.2+v.2+w.2 = u.1)) ∨
  cycle u v w ∨ cycle u w v

def flags (E : Type) [AddCommGroup E] : Model (Label E) :=
  ⟨fun u v w => (u=v ∧ v=w) ∨ link u v w,fun _ => .inl ⟨rfl,rfl⟩⟩

lemma cycle.rotate (h : cycle u v w) : cycle v w u := ⟨h.2.1,h.2.2,h.1⟩

lemma link.rotate (h : link u v w) : link v w u := by
  rcases h with ⟨a,b,c⟩|h|h
  · left
    rw [show v.2+w.2+u.2 = u.2+v.2+w.2 by ac_rfl,← a]
    exact ⟨b,rfl,c⟩
  · exact .inr (.inl h.rotate)
  · exact .inr (.inr h.rotate.rotate)

lemma flags_rotate (h : (flags E).H u v w) : (flags E).H v w u := by
  rcases h with ⟨rfl,rfl⟩|h
  · exact (flags E).diag _
  · exact .inr h.rotate

lemma link.map (f : E →+ D) (h : link u v w) :
    link (Prod.map f f u) (Prod.map f f v) (Prod.map f f w) := by
  have nxt {x : Label E} {y : E} (e : follows x y) :
      follows (Prod.map f f x) (f y) := by
    simp only [follows,Prod.map_fst,Prod.map_snd,← map_add]
    exact e.imp (congrArg f) (congrArg f)
  rcases h with ⟨a,b,c⟩|e|e
  · refine .inl ⟨congrArg f a,congrArg f b,?_⟩
    simp only [Prod.map_fst,Prod.map_snd,← map_add]
    exact c.imp (fun t => (congrArg f t).trans (map_zero f)) (congrArg f)
  · exact .inr (.inl ⟨nxt e.1,nxt e.2.1,nxt e.2.2⟩)
  · exact .inr (.inr ⟨nxt e.1,nxt e.2.1,nxt e.2.2⟩)

lemma distinct.irrefl [Module F E] (h : distinct u) : ¬ link u u u := by
  have a : ¬follows u u.1 := fun e =>
    e.elim (fun t => h.2.2 t.symm) (fun t => h.2.1 (by simpa using t.symm))
  simp [link,cycle,a,double,h.2.1,h.2.2]

abbrev Plane (E : Type) := F × F × E

def ray (i : F) : Plane E := (i,1,0)
def down (i : F) : Plane E →+ F × E where
  toFun x := (x.1+i*x.2.1,x.2.2)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; abel

def valid (u : Label (F × E)) := u.1.2 ≠ 0 ∧ distinct u

def center (u : Label (Plane E)) :=
  valid u ∧ u.1.2.2 = 0 ∧ u.2.2.2 = 0

def high (i : F) (u : Label (Plane E)) := valid (Prod.map (down i) (down i) u)

def low (i : F) (u : Label (Plane E)) := u.1 = ray i ∧ u.2.2.2 ≠ 0

def side (i : F) (u : Label (Plane E)) := high i u ∨ low i u

def part (j : Fin 3) (u : Label (Plane E)) :=
  ![center,side 0,side 1] j u

variable {x y z : Label (Plane E)} {i j : F}

lemma high.off (h : high i x) : x.1.2.2 ≠ 0 := h.1

lemma high.valid (h : high i x) : valid x := by
  refine ⟨fun e => h.off (congrArg Prod.snd e),
    fun e => h.off (congrArg (fun a : Plane E => a.2.2) e),?_,fun e => h.2.2.2 (congrArg (down i) e)⟩
  exact fun e => h.2.2.1 ((congrArg (down i) e).trans (map_zero _))

lemma low.valid (h : low i x) : valid x := by
  have p := h.2
  simp [Projective.valid,distinct,h.1,ray]
  exact ⟨fun e => p (congrArg (fun a : Plane E => a.2.2) e),
    fun e => p (congrArg (fun a : Plane E => a.2.2) e)⟩

lemma part.valid {r : Fin 3} (h : part r x) : valid x := by
  fin_cases r
  · exact (show center x from h).1
  · exact (show side 0 x from h).elim high.valid low.valid
  · exact (show side 1 x from h).elim high.valid low.valid

lemma low.next {a : Plane E} (h : low i x) (e : follows x a) : a.2.2 ≠ 0 := by
  have t := h.1
  rcases e with rfl|rfl
  · exact h.2
  · simpa [t,ray] using h.2

variable [Module F E]

lemma high.avoid (h : high i x) : ¬ follows x (ray i) := by
  have e : down i (ray i : Plane E) = 0 := by simp [down,ray,double]
  rcases h with ⟨_,_,g,k⟩
  change down i x.2 ≠ 0 at g
  change down i x.2 ≠ down i x.1 at k
  rintro (u|u)
  · exact g ((congrArg (down i) u).symm.trans e)
  · have a := (congrArg (down i) u).symm.trans e
    rw [map_add] at a
    exact k (add_left_cancel (a.trans (double _).symm))

lemma high.no_low (h : high i x) (g : low i y) : ¬ follows x y.1 := g.1.symm ▸ h.avoid

end Shannon.Layer.Active.Projective
