module

public import F2Corners.Axes

/-!
# A certificate of uniqueness from pair marginals

Put a nonnegative integer price on each pair. Every triple pays at
least a fixed total and every supported triple pays exactly that total.
The assembled word must then pay exactly this amount at every position.

Among triples attaining equality, each has a pair identifying it after
triples of lower level are removed. Induction on the level recovers
the number of occurrences of every triple.
-/

@[expose] public section
noncomputable section
namespace F2Corners
open scoped Classical
open Fintype Word

variable {S J : Type}

/-- Information stored on one pair. At the stated level, its only
remaining completion must use the specified symbol. -/
structure Edge (S : Type) where
  cost : ℕ
  level : ℕ
  tip : S

structure Separator (S : Type) where
  base : ℕ
  a : S × S → Edge S
  b : S × S → Edge S
  d : S × S → Edge S

namespace Separator
variable (P : Separator S)

def cost (t : Triple S) :=
  (P.a (yz t)).cost + (P.b (xz t)).cost + (P.d (xy t)).cost

def level (t : Triple S) :=
  min (P.a (yz t)).level (min (P.b (xz t)).level (P.d (xy t)).level)

/-- All pairs of minimum level must predict the missing symbol. -/
def ValidAt (t : Triple S) : Prop :=
  P.base ≤ P.cost t ∧ (P.cost t = P.base →
    ((P.a (yz t)).level = P.level t → (P.a (yz t)).tip = x t) ∧
    ((P.b (xz t)).level = P.level t → (P.b (xz t)).tip = y t) ∧
    ((P.d (xy t)).level = P.level t → (P.d (xy t)).tip = z t))

private lemma private_pair (h : ∀ t, P.ValidAt t) (t : Triple S) (ht : P.cost t = P.base) :
    ∃ p : Triple S → S × S, (p = yz ∨ p = xz ∨ p = xy) ∧
      ∀ q, P.cost q = P.base → p q = p t → q ≠ t → P.level q < P.level t := by
  have hp := (h t).2 ht
  by_cases ha : (P.a (yz t)).level = P.level t
  · refine ⟨yz, .inl rfl, ?_⟩
    intro q hq he hn
    by_contra! hl
    have eq : (P.a (yz q)).level = P.level q :=
      le_antisymm (by rw [he, ha]; exact hl) (min_le_left _ _)
    apply hn
    have hx : x q = x t := by rw [← ((h q).2 hq).1 eq, he, hp.1 ha]
    exact Prod.ext hx he
  by_cases hb : (P.b (xz t)).level = P.level t
  · refine ⟨xz, .inr (.inl rfl), ?_⟩
    intro q hq he hn
    by_contra! hl
    have eq : (P.b (xz q)).level = P.level q :=
      le_antisymm (by rw [he, hb]; exact hl) ((min_le_right _ _).trans (min_le_left _ _))
    have hy : y q = y t := by rw [← ((h q).2 hq).2.1 eq, he, hp.2.1 hb]
    exact hn (Prod.ext (Prod.mk.inj he).1 (Prod.ext hy (Prod.mk.inj he).2))
  have hd : (P.d (xy t)).level = P.level t := by unfold level at *; omega
  refine ⟨xy, .inr (.inr rfl), ?_⟩
  intro q hq he hn
  by_contra! hl
  have eq : (P.d (xy q)).level = P.level q :=
    le_antisymm (by rw [he, hd]; exact hl) ((min_le_right _ _).trans (min_le_right _ _))
  have hz : z q = z t := by rw [← ((h q).2 hq).2.2 eq, he, hp.2.2 hd]
  exact hn (Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 hz))

variable [Fintype J] {u v : J → Triple S}

private lemma sums {T : Type} (f : T → ℕ) (g : J → T) (w : Word g) :
    (∑ i, f (w.val i)) = ∑ i, f (g i) := by
  obtain ⟨e, he⟩ := w.order
  rw [← he]
  exact Equiv.sum_comp e (f ∘ g)

private lemma tight (h : ∀ t, P.ValidAt t) (hu : ∀ i, P.cost (u i) = P.base)
    (he : ∀ p, p = yz ∨ p = xz ∨ p = xy → ∀ f : S × S → ℕ,
      ∑ i, f (p (v i)) = ∑ i, f (p (u i))) :
    ∀ i, P.cost (v i) = P.base := by
  have sum : (∑ i, P.cost (v i)) = ∑ i, P.cost (u i) := by
    simp only [cost, Finset.sum_add_distrib]
    rw [he yz (.inl rfl) (fun p => (P.a p).cost), he xz (.inr (.inl rfl)) (fun p => (P.b p).cost),
      he xy (.inr (.inr rfl)) (fun p => (P.d p).cost)]
  intro i
  apply le_antisymm _ (h _).1
  by_contra! hi
  apply ne_of_lt _ sum.symm
  exact (Finset.sum_lt_sum (fun j _ => (hu j).le.trans (h _).1)
    ⟨i, Finset.mem_univ _, (hu i).le.trans_lt hi⟩)

variable [Fintype S]

private lemma fiber_sum (v : J → Triple S) (p : Triple S → S × S) (s : S × S) :
    (∑ t, if p t = s then hist v t else 0) = ∑ i, if p (v i) = s then 1 else 0 := by
  rw [← Fintype.sum_fiberwise v (fun i => if p (v i) = s then 1 else 0 : J → ℕ)]
  refine Fintype.sum_congr _ _ fun t => ?_
  have h (i : {i // v i = t}) : v i.val = t := i.property
  simp only [h]
  split <;> simp [hist]
  congr 1
  exact Subsingleton.elim _ _

private lemma counts (h : ∀ t, P.ValidAt t) (hu : ∀ i, P.cost (u i) = P.base)
    (he : ∀ p, p = yz ∨ p = xz ∨ p = xy → ∀ f : S × S → ℕ,
      ∑ i, f (p (v i)) = ∑ i, f (p (u i))) (t : Triple S) : hist v t = hist u t := by
  have hv := P.tight h hu he
  have away (q : Triple S) (hq : P.cost q ≠ P.base) : hist v q = hist u q := by
    have nv (i : J) : v i ≠ q := fun e => hq (e ▸ hv i)
    have nu (i : J) : u i ≠ q := fun e => hq (e ▸ hu i)
    simp [hist, nv, nu]
  induction t using (measure P.level).wf.induction with
  | h t ih =>
    by_cases ht : P.cost t = P.base
    · obtain ⟨p, hp, unique⟩ := P.private_pair h t ht
      have sum := he p hp (fun a => if a = p t then 1 else 0)
      simp only [← fiber_sum] at sum
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),
          ← Finset.sum_erase_add Finset.univ (fun q => if p q = p t then hist u q else 0)
            (Finset.mem_univ t), ite_eq_left rfl, ite_eq_left rfl] at sum
      have other : ∀ q ∈ Finset.univ.erase t, (if p q = p t then hist v q else 0) =
          (if p q = p t then hist u q else 0) := by
        intro q hq
        split
        · next eq =>
          by_cases hq' : P.cost q = P.base
          · exact ih q (unique q hq' eq (Finset.mem_erase.mp hq).1)
          exact away q hq'
        · rfl
      rw [Finset.sum_congr rfl other] at sum
      exact add_left_cancel sum
    exact away _ ht

/-- A separator for single letters proves rigidity for words of any
length, with arbitrary multiplicities on the tight rows. -/
theorem rigid (h : ∀ t, P.ValidAt t) (hu : ∀ i, P.cost (u i) = P.base) : Rigid u := by
  intro i j k a
  let v (r : J) := (x (i.val r), y (i.val r), z (j.val r))
  have he : ∀ p, p = yz ∨ p = xz ∨ p = xy → ∀ f : S × S → ℕ,
      ∑ r, f (p (v r)) = ∑ r, f (p (u r)) := by
    rintro _ (rfl | rfl | rfl) f
    · refine Eq.trans ?_ (sums f (yz ∘ u) (map yz k))
      apply Fintype.sum_congr
      intro r
      exact congrArg f (Prod.ext (congrFun (congrArg val a.2.1) r)
        (congrFun (congrArg val a.2.2) r))
    · refine Eq.trans ?_ (sums f (xz ∘ u) (map xz j))
      apply Fintype.sum_congr
      intro r
      exact congrArg f (Prod.ext (congrFun (congrArg val a.1) r) rfl)
    · exact sums f (xy ∘ u) (map xy i)
  obtain ⟨w, hw⟩ := word_of_hist (P.counts h hu he)
  refine ⟨w, ?_, ?_, ?_⟩ <;> apply Word.ext <;> simp only [Word.map, hw] <;> rfl

end Separator
end F2Corners
