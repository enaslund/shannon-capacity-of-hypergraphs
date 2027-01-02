module

public import Shannon.Potential

@[expose] public section

/-!
# A finite sequence of readings

At each stage the second difference must be nonnegative on triples
that survived the previous stages. Only its zero set passes on.
This includes the case of measuring a real coordinate, since its
square makes equality imply agreement of all three measurements.
-/

namespace Shannon
noncomputable section
open MeasureTheory Finset

inductive Staged {X : Type} [MeasurableSpace X] : Weak X → Weak X → Prop
  | done {R S} (h : ∀ x y z, R x y z → S x y z) : Staged R S
  | read {R S} (f : X → ℝ) (hf : Measurable f)
      (le : ∀ x y z, R x y z → 2*f y ≤ f x+f z)
      (next : Staged (fun x y z => R x y z ∧ f x + f z ≤ 2*f y) S) : Staged R S

namespace Staged
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R S T : Weak X}

lemma weaken (h : Staged R S) (e : ∀ x y z, T x y z → R x y z) : Staged T S := by
  induction h generalizing T with
  | done a => exact .done (fun x y z h => a x y z (e x y z h))
  | read f hf a _ ih =>
    exact .read f hf (fun x y z h => a x y z (e x y z h))
      (ih fun x y z h => ⟨e x y z h.1,h.2⟩)

lemma trans (h : Staged R S) (e : Staged S T) : Staged R T := by
  induction h with
  | done a => exact e.weaken a
  | read f hf a _ ih => exact .read f hf a (ih e)

lemma mono (h : Staged R S) (e : ∀ x y z, S x y z → T x y z) : Staged R T :=
  h.trans (.done e)

lemma keep (h : Staged R S) (T : Weak X) :
    Staged (fun x y z => R x y z ∧ T x y z) (fun x y z => S x y z ∧ T x y z) := by
  induction h with
  | done a => exact .done (fun x y z h => ⟨a x y z h.1,h.2⟩)
  | read f hf a _ ih =>
    exact .read f hf (fun x y z h => a x y z h.1)
      (ih.weaken fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)

lemma map (h : Staged R S) {g : Y → X} (hg : Measurable g) :
    Staged (fun x y z => R (g x) (g y) (g z)) (fun x y z => S (g x) (g y) (g z)) := by
  induction h with
  | done a => exact .done (fun _ _ _ => a _ _ _)
  | read f hf a _ ih => exact .read (f ∘ g) (hf.comp hg) (fun _ _ _ => a _ _ _) ih

lemma measure (f : X → ℝ) (hf : Measurable f)
    (le : ∀ x y z, R x y z → 2*f y ≤ f x+f z) :
    Staged R (fun x y z => R x y z ∧ f x = f y ∧ f y = f z) := by
  refine .read f hf le (.read (fun x => (f x)^2) (hf.pow_const _) ?_ (.done ?_))
  · rintro x y z ⟨h,h'⟩
    have hh := (le x y z h).antisymm h'
    nlinarith only [sq_nonneg (f x - f z),congrArg (fun t : ℝ => t^2) hh]
  · rintro x y z ⟨⟨h,h'⟩,he⟩
    have hh := (le x y z h).antisymm h'
    have a : f x = f z := by nlinarith [congrArg (fun t : ℝ => t^2) hh]
    exact ⟨h,by linarith,by linarith⟩

lemma both (h : Staged R S) (h' : Staged R T) :
    Staged R (fun x y z => S x y z ∧ T x y z) := by
  have a := (h.keep R).weaken (T := R) (fun _ _ _ hr => ⟨hr,hr⟩)
  exact a.trans (((h'.keep S).weaken fun _ _ _ hr => hr.symm).mono fun _ _ _ hr => hr.symm)

lemma all {ι : Type} [Finite ι] {U : ι → Weak X} (h : ∀ i, Staged R (U i)) :
    Staged R (fun x y z => ∀ i, U i x y z) := by
  classical
  have aux (s : Finset ι) : Staged R (fun x y z => ∀ i ∈ s, U i x y z) := by
    induction s using Finset.induction_on with
    | empty => exact .done (by simp)
    | @insert i s hi ih => exact ((h i).both ih).mono (by simp)
  let := Fintype.ofFinite ι
  simpa using aux univ

end Staged

/-- A progression lying wholly in a set. -/
def inside {X : Type} [Add X] (E : Set X) : Weak X :=
  fun x y z => x ∈ E ∧ y ∈ E ∧ z ∈ E ∧ x+z = y+y

def Separates {X : Type} [MeasurableSpace X] [AddCommMonoid X] (q : ℕ) (E : Set X) :=
  Staged (inside E) (fun x y _ => q • x = q • y)

lemma Potential.separates {d q : ℕ} {E : Set (Torus d)} {f : Torus d → ℝ}
    (h : Potential q E f) (hf : Measurable f) : Separates q E :=
  .read f hf (fun _ _ _ ⟨hx,hy,hz,e⟩ => (h hx hy hz e).1)
    (.done fun _ _ _ ⟨⟨hx,hy,hz,e⟩,he⟩ => (h hx hy hz e).2 he)

end
end Shannon
