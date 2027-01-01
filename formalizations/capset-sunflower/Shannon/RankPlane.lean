module

public import Shannon.RankImage

@[expose] public section

/-!
# Projecting a plane and an extension

A basis x, y of the lower plane and an extension z have independent,
uniform images under a random linear map. The finite test gives the
same answer for every such basis. In a cycle of planes the common
line supplies the first basis vector in all three tests.
-/

noncomputable section
namespace Shannon.Layer.Active.Selection
open Tensor Flags Projective
open scoped Classical BigOperators
variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {T : Space E} {X Y Z : Flag E} {x y z : E}

private lemma outside {d : ℕ} (h : Dims d (T, adjoin T z)) : z ∉ T := by
  intro m
  have e := h.2.2
  change Module.finrank F (adjoin T z) = d + 1 at e
  rw [le_antisymm (adjoin_le le_rfl m) (le_adjoin _ _),
    show Module.finrank F T = d from h.2.1] at e
  omega

omit [Finite E] in
private lemma nonzero (h : 0 < Module.finrank F T) : ∃ x ∈ T, x ≠ (0 : E) :=
  T.ne_bot_iff.mp (by rintro rfl; simp at h)

private lemma plane (h : Module.finrank F T = 2) :
    ∃ x y : E, distinct (x, y) ∧ adjoin (adjoin ⊥ x) y = T := by
  obtain ⟨x, hx, nx⟩ := nonzero (by rw [h]; omega : 0 < Module.finrank F T)
  have d : Module.finrank F (adjoin ⊥ x) = 1 := by
    rw [Flags.rank (show x ∉ (⊥ : Space E) from nx), finrank_bot]
  have lt : (adjoin ⊥ x : Set E) ⊂ T := by
    refine ⟨adjoin_le bot_le hx, fun q => ?_⟩
    have e : adjoin ⊥ x = T := le_antisymm (adjoin_le bot_le hx) q
    rw [e, h] at d
    contradiction
  obtain ⟨y, hy, n⟩ := Set.exists_of_ssubset lt
  refine ⟨x, y, ⟨nx, fun e => n ?_, fun e => n ?_⟩, ?_⟩
  · exact (show y = 0 from e).symm ▸ (adjoin (⊥ : Space E) x).zero_mem
  · exact (show y = x from e).symm ▸ here ⊥ x
  apply Submodule.eq_of_le_of_finrank_eq (adjoin_le (adjoin_le bot_le hx) hy)
  rw [Flags.rank (show y ∉ adjoin ⊥ x from n), d, h]

variable {f : E →ₗ[F] Seven.Vector}

/-- Every basis adapted to the flag passes the finite test. -/
def accepts (f : E →ₗ[F] Seven.Vector) (X : Flag E) :=
  ∀ ⦃u v w : E⦄, u ∈ X.1 → v ∈ X.1 → distinct (u, v) → w ∈ X.2 → w ∉ X.1 →
    Seven.takes (f u) (f v) (f w)

omit [Finite E] in
private lemma choices (h : adjoin (adjoin ⊥ x) y = T) {v : E} (p : v ∈ T) :
    v = 0 ∨ v = x ∨ v = y ∨ v = x + y := by
  have line {u : E} (t : u ∈ adjoin ⊥ x) : u = 0 ∨ u = x := by
    rcases cases_mem t with a | ⟨w, a, rfl⟩
    · exact Or.inl a
    · exact Or.inr (by rw [show w = 0 from a, zero_add])
  rw [← h] at p
  rcases cases_mem p with a | ⟨w, a, rfl⟩
  · exact (line a).imp_right Or.inl
  rcases line a with rfl | rfl <;> simp

/- Swaps and elementary additions generate all adapted bases over the binary field. -/
omit [Finite E] in
private lemma accepted (h : adjoin (adjoin ⊥ x) y = T)
    (e : Seven.takes (f x) (f y) (f z)) : accepts f (T, adjoin T z) := by
  intro u v w hu hv d hw n
  obtain ⟨s, hs, rfl⟩ := (cases_mem hw).resolve_left n
  have a : Seven.takes (f x) (f y) (f (s + z)) := by
    rcases choices h hs with rfl | rfl | rfl | rfl
    · rwa [zero_add]
    · rw [map_add]; exact Seven.shift e
    · rw [map_add]; exact Seven.swap (Seven.shift (Seven.swap e))
    · rw [add_assoc, map_add, map_add]
      exact Seven.shift (Seven.swap (Seven.shift (Seven.swap e)))
  have b := (choices h hu).resolve_left d.1
  have c := (choices h hv).resolve_left d.2.1
  have k : v ≠ u := d.2.2
  have bx := Seven.add a
  have by' := Seven.add (Seven.swap a)
  rw [add_comm (f y)] at by'
  rcases b with h | h | h <;> rcases c with e | e | e <;> rw [h, e] at k ⊢
  · exact (k rfl).elim
  · exact a
  · rw [map_add]; exact bx
  · exact Seven.swap a
  · exact (k rfl).elim
  · rw [map_add]; exact by'
  · rw [map_add]; exact Seven.swap bx
  · rw [map_add]; exact Seven.swap by'
  · exact (k rfl).elim

private lemma plane_hit (h : Dims 2 (T, adjoin T z)) (p : accepts f (T, adjoin T z))
    (a : distinct (x, y)) (e : adjoin (adjoin ⊥ x) y = T) : Seven.takes (f x) (f y) (f z) := by
  refine p ?_ ?_ a (here T z) (outside h)
  · change x ∈ T
    rw [← e]
    exact le_adjoin _ _ (here ⊥ x)
  · change y ∈ T
    rw [← e]
    exact here _ _

/-- In a star all three flags use the same plane. In a cycle choose a
nonzero vector on the common line and start each basis with it. -/
lemma avoids (d : Dims 2 X) (e : Dims 2 Y) (g : Dims 2 Z)
    (a : accepts f X) (b : accepts f Y) (c : accepts f Z) (h : Edge X Y Z) : False := by
  rcases h with ⟨T, x, y, z, h, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · obtain ⟨u, v, p, q⟩ := plane (T := T) d.2.1
    have t := plane_hit g c p q
    rw [show z = x + y by rw [← add_zero (x + y), ← double z, ← add_assoc, h, zero_add],
      map_add] at t
    exact Seven.star (plane_hit d a p q) (plane_hit e b p q) t
  have n : x ∉ T := fun u => outside g (le_adjoin _ _ u)
  have dx : Module.finrank F (adjoin T x) = 2 := d.2.1
  rw [Flags.rank n] at dx
  obtain ⟨u, hu, nu⟩ := nonzero (by omega : 0 < Module.finrank F T)
  have eq : adjoin ⊥ u = T := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le hu)
    rw [Flags.rank (show u ∉ (⊥ : Space E) from nu), finrank_bot]
    omega
  have key {v w : E} (h : Dims 2 (pair T v w)) (j : accepts f (pair T v w))
      (nv : v ∉ T) : Seven.takes (f u) (f v) (f w) := by
    refine plane_hit h j ⟨nu, fun t => nv ?_, fun t => nv ?_⟩ (by rw [eq])
    · exact (show v = 0 from t).symm ▸ T.zero_mem
    · exact (show v = u from t).symm ▸ hu
  exact Seven.cycle (key d a n) (key e b fun t => outside d (le_adjoin _ _ t))
    (key g c fun t => outside e (le_adjoin _ _ t))

set_option synthInstance.maxSize 512 in
/-- Evaluate a random linear map on one adapted basis. The three
images are uniform because any prescribed images extend to a linear map. -/
theorem density (h : Dims 2 X) :
    (𝔼 f : E →ₗ[F] Seven.Vector, ind (accepts f X)) = 23891 / 65536 := by
  obtain ⟨x, y, a, b⟩ := plane (T := X.1) h.2.1
  have lt : (X.1 : Set E) ⊂ X.2 := by
    refine ⟨h.1, fun q => ?_⟩
    have v := h.2.1
    rw [le_antisymm h.1 q, h.2.2] at v
    contradiction
  obtain ⟨z, hz, n⟩ := Set.exists_of_ssubset lt
  have v : adjoin X.1 z = X.2 := Submodule.eq_of_le_of_finrank_eq (adjoin_le h.1 hz)
    (by rw [Flags.rank (show z ∉ X.1 from n), h.2.1, h.2.2])
  have ex : (X.1, adjoin X.1 z) = X := by rw [v]
  let π : (E →ₗ[F] Seven.Vector) →+ Seven.Vector × Seven.Vector × Seven.Vector :=
    AddMonoidHom.mk' (fun g => (g x, g y, g z)) (fun _ _ => rfl)
  have onto : Function.Surjective π := by
    rintro ⟨u, w, t⟩
    obtain ⟨g, hg⟩ := project_vectors a (u, w)
    obtain ⟨k, hk, rfl⟩ := (g.domRestrict X.1).exists_extend_of_notMem (v := z) n t
    have eq (s) (hs : s ∈ X.1) : k s = g s := DFunLike.congr_fun hk ⟨s, hs⟩
    change (g x, g y) = (u, w) at hg
    refine ⟨k, ?_⟩
    change (k x, k y, k z) = (u, w, k z)
    rw [eq x (by rw [← b]; exact le_adjoin _ _ (here ⊥ x)), eq y (by rw [← b]; exact here _ _),
      show g x = u from congrArg Prod.fst hg, show g y = w from congrArg Prod.snd hg]
  refine Eq.trans ?_ ((mean_onto π onto _).trans Seven.frequency)
  refine Finset.expect_congr rfl fun f _ => ?_
  change ind (accepts f X) = ind (Seven.takes (f x) (f y) (f z))
  have d : Dims 2 (X.1, adjoin X.1 z) := ex.symm ▸ h
  rw [← ex]
  exact congrArg ind (propext ⟨fun p => plane_hit d p a b, accepted b⟩)

end Shannon.Layer.Active.Selection
