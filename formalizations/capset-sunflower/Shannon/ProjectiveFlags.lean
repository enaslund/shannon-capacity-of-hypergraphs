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

abbrev Label (E : Type) := E × E

variable {E D : Type} [AddCommGroup E] [AddCommGroup D]
  {u v w : Label E}

def distinct (u : Label E) := u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.2 ≠ u.1

def follows (u : Label E) (x : E) := x = u.2 ∨ x = u.1 + u.2

def cycle (u v w : Label E) := follows u v.1 ∧ follows v w.1 ∧ follows w u.1

def link (u v w : Label E) :=
  (u.1 = v.1 ∧ u.1 = w.1 ∧ (u.2 + v.2 + w.2 = 0 ∨ u.2 + v.2 + w.2 = u.1)) ∨
  cycle u v w ∨ cycle u w v

def flags (E : Type) [AddCommGroup E] : Model (Label E) :=
  ⟨fun u v w => (u = v ∧ v = w) ∨ link u v w, fun _ => .inl ⟨rfl, rfl⟩⟩

lemma cycle.rotate (h : cycle u v w) : cycle v w u := ⟨h.2.1, h.2.2, h.1⟩

lemma link.rotate (h : link u v w) : link v w u := by
  rcases h with ⟨a, b, c⟩|h|h
  · left
    rw [show v.2 + w.2 + u.2 = u.2 + v.2 + w.2 by ac_rfl, ← a]
    exact ⟨b, rfl, c⟩
  · exact .inr (.inl h.rotate)
  · exact .inr (.inr h.rotate.rotate)

lemma flags_rotate (h : (flags E).H u v w) : (flags E).H v w u := by
  rcases h with ⟨rfl, rfl⟩|h
  · exact (flags E).diag _
  · exact .inr h.rotate

lemma link.map (f : E →+ D) (h : link u v w) :
    link (Prod.map f f u) (Prod.map f f v) (Prod.map f f w) := by
  have nxt {x : Label E} {y : E} (e : follows x y) :
      follows (Prod.map f f x) (f y) := by
    simp only [follows, Prod.map_fst, Prod.map_snd, ← map_add]
    exact e.imp (congrArg f) (congrArg f)
  rcases h with ⟨a, b, c⟩|e|e
  · refine .inl ⟨congrArg f a, congrArg f b, ?_⟩
    simp only [Prod.map_fst, Prod.map_snd, ← map_add]
    exact c.imp (fun t => (congrArg f t).trans (map_zero f)) (congrArg f)
  · exact .inr (.inl ⟨nxt e.1, nxt e.2.1, nxt e.2.2⟩)
  · exact .inr (.inr ⟨nxt e.1, nxt e.2.1, nxt e.2.2⟩)

lemma distinct.irrefl [Module F E] (h : distinct u) : ¬ link u u u := by
  have a : ¬follows u u.1 := fun e =>
    e.elim (fun t => h.2.2 t.symm) (fun t => h.2.1 (by simpa using t.symm))
  simp [link, cycle, a, double, h.2.1, h.2.2]

abbrev Plane (E : Type) := F × F × E

def ray (i : F) : Plane E := (i, 1, 0)
def down (i : F) : Plane E →+ F × E where
  toFun x := (x.1 + i * x.2.1, x.2.2)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; abel

def valid (u : Label (F × E)) := u.1.2 ≠ 0 ∧ distinct u

def center (u : Label (Plane E)) :=
  valid u ∧ u.1.2.2 = 0 ∧ u.2.2.2 = 0

def high (i : F) (u : Label (Plane E)) := valid (Prod.map (down i) (down i) u)

def low (i : F) (u : Label (Plane E)) := u.1 = ray i ∧ u.2.2.2 ≠ 0

def side (i : F) (u : Label (Plane E)) := high i u ∨ low i u

def part (j : Fin 3) (u : Label (Plane E)) :=
  ![center, side 0, side 1] j u

variable {x y z : Label (Plane E)} {i j : F}

lemma high.off (h : high i x) : x.1.2.2 ≠ 0 := h.1

lemma high.valid (h : high i x) : valid x := by
  refine ⟨fun e => h.off (congrArg Prod.snd e),
    fun e => h.off (congrArg (fun a : Plane E => a.2.2) e), ?_, fun e =>
      h.2.2.2 (congrArg (down i) e)⟩
  exact fun e => h.2.2.1 ((congrArg (down i) e).trans (map_zero _))

lemma low.valid (h : low i x) : valid x := by
  have p := h.2
  simp [Projective.valid, distinct, h.1, ray]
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
  · simpa [t, ray] using h.2

variable [Module F E]

lemma high.avoid (h : high i x) : ¬ follows x (ray i) := by
  have e : down i (ray i : Plane E) = 0 := by simp [down, ray, double]
  rcases h with ⟨_, _, g, k⟩
  change down i x.2 ≠ 0 at g
  change down i x.2 ≠ down i x.1 at k
  rintro (u|u)
  · exact g ((congrArg (down i) u).symm.trans e)
  · have a := (congrArg (down i) u).symm.trans e
    rw [map_add] at a
    exact k (add_left_cancel (a.trans (double _).symm))

lemma high.no_low (h : high i x) (g : low i y) : ¬ follows x y.1 := g.1.symm ▸ h.avoid

end Shannon.Layer.Active.Projective

/-!
## From subspace flags to pairs of vectors

For a flag of dimensions one and two, take the unique nonzero
lower point and either of its two extensions. Both choices of
extension give the same equations modulo the lower.
-/

namespace Shannon.Layer.Active.Projective
open Flags
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {X Y Z : Flag E} {u v w : Label E}

structure BasisAt (X : Flag E) (u : Label E) : Prop where
  dims : Dims 1 X
  here : u.1 ∈ X.1
  nonzero : u.1 ≠ 0
  member : u.2 ∈ X.2
  outside : u.2 ∉ X.1

lemma choose_basis (h : Dims 1 X) : ∃ u, BasisAt X u := by
  obtain ⟨x, hx, a⟩ := X.1.ne_bot_iff.mp fun e => by
    have t := h.2.1
    rw [e, finrank_bot] at t
    contradiction
  have lt : (X.1 : Set E) ⊂ X.2 := by
    refine ⟨h.1, fun q => ?_⟩
    have e : X.1 = X.2 := le_antisymm h.1 q
    have t := h.2.1
    rw [e, h.2.2] at t
    contradiction
  obtain ⟨y, hy, b⟩ := Set.exists_of_ssubset lt
  exact ⟨(x, y), h, hx, a, hy, b⟩

lemma BasisAt.distinct (h : BasisAt X u) : distinct u := by
  refine ⟨h.nonzero, fun e => h.outside ?_, fun e => h.outside ?_⟩
  · rw [e]; exact X.1.zero_mem
  · rw [e]; exact h.here

private lemma BasisAt.lower (h : BasisAt X u) {x : E} (p : x ∈ X.1) :
    x = 0 ∨ x = u.1 := by
  have e : adjoin ⊥ u.1 = X.1 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le h.here)
    rw [Flags.rank (show u.1 ∉ (⊥ : Space E) from h.nonzero), finrank_bot, h.dims.2.1]
  rw [← e] at p
  rcases cases_mem p with t|⟨a, b, rfl⟩
  · exact .inl t
  · right; rw [show a = 0 from b, zero_add]

private lemma BasisAt.extension (h : BasisAt X u) {x : E} (p : x ∈ X.2) (q : x ∉ X.1) :
    follows u x := by
  have e : adjoin X.1 u.2 = X.2 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le h.dims.1 h.member)
    rw [Flags.rank h.outside, h.dims.2.1, h.dims.2.2]
  rw [← e] at p
  rcases (cases_mem p).resolve_left q with ⟨t, m, rfl⟩
  rcases h.lower m with rfl|rfl
  · exact .inl (zero_add _)
  · exact .inr rfl

private lemma arrow {T : Space E} {x y z : E}
    (h : BasisAt (pair T x y) u) (g : BasisAt (pair T y z) v) : follows u v.1 := by
  have e : adjoin T y ≤ adjoin (adjoin T x) y :=
    adjoin_le ((le_adjoin _ _).trans (le_adjoin _ _)) (here _ _)
  apply h.extension (e g.here)
  intro a
  have le : adjoin T y ≤ adjoin T x := by
    intro t ht
    rcases g.lower ht with rfl|rfl
    · exact Submodule.zero_mem _
    · exact a
  have k : (pair T x y).2 ≤ (pair T x y).1 := adjoin_le le_rfl (le (here T y))
  have q := h.dims.2.1
  rw [le_antisymm h.dims.1 k, h.dims.2.2] at q
  contradiction

private lemma shift {T : Space E} {x : E} (h : BasisAt (T, adjoin T x) u) :
    ∃ t ∈ T, u.2 = t + x := (cases_mem h.member).resolve_left h.outside

lemma of_edge (a : BasisAt X u) (b : BasisAt Y v) (c : BasisAt Z w) (h : Edge X Y Z) :
    link u v w := by
  rcases h with ⟨T, x, y, z, t, rfl, rfl, rfl⟩|⟨T, x, y, z, rfl, rfl, rfl⟩
  · refine .inl ⟨((a.lower b.here).resolve_left b.nonzero).symm,
      ((a.lower c.here).resolve_left c.nonzero).symm, a.lower ?_⟩
    obtain ⟨i, hi, e⟩ := shift a
    obtain ⟨j, hj, f⟩ := shift b
    obtain ⟨k, hk, g⟩ := shift c
    rw [e, f, g, show i + x + (j + y) + (k + z) = i + j + k + (x + y + z) by ac_rfl, t, add_zero]
    exact T.add_mem (T.add_mem hi hj) hk
  · exact .inr (.inl ⟨arrow a b, arrow b c, arrow c a⟩)

end Shannon.Layer.Active.Projective
