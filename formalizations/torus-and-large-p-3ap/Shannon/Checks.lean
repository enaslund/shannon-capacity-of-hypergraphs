module

public import Shannon.Dyadic

@[expose] public section

/-!
# Readings with optional checks on dyadic torsion

A check recovers a character once its value after a bounded
number of doublings has been recovered. A measurable set records
on which branches the check is needed. This set must be common
to a whole surviving progression, so inactive copies can submit
a zero digit when the check is synchronized across a product.
-/

namespace Shannon
noncomputable section
open MeasureTheory Finset

/-- Whether the branches may be distinguished, and whether arbitrary
positive multipliers may be used in projections. -/
class Policy where
  split : Prop
  unrestricted : Bool

abbrev joint : Policy := ⟨False,false⟩
abbrev separate : Policy := ⟨True,false⟩

inductive Tested [p : Policy] {X : Type} [MeasurableSpace X] [AddCommGroup X] :
    Weak X → Weak X → Prop
  | done {R S} (h : ∀ x y z, R x y z → S x y z) : Tested R S
  | read {R S} (f : X → ℝ) (hf : Measurable f)
      (le : ∀ x y z, R x y z → 2*f y ≤ f x + f z)
      (next : Tested (fun x y z => R x y z ∧ f x + f z ≤ 2*f y) S) : Tested R S
  | check {R S} (ok : p.split) (f : X →+ UnitAddCircle) (hf : Measurable f)
      (B : ℕ) (E : Set X) (he : MeasurableSet E)
      (common : ∀ x y z, R x y z → (x ∈ E ↔ y ∈ E) ∧ (x ∈ E ↔ z ∈ E))
      (bits : ∀ x y z, R x y z → x ∈ E → (2^B : ℕ) • f x = (2^B : ℕ) • f y)
      (rest : Tested (fun x y z => R x y z ∧ (x ∈ E → f x = f y)) S) : Tested R S

variable [p : Policy] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [AddCommGroup X] [AddCommGroup Y] {R S T : Weak X}

lemma Staged.tested (h : Staged R S) : Tested R S := by
  induction h with
  | done a => exact .done a
  | read f hf a _ ih => exact .read f hf a ih

namespace Tested

lemma plain (h : Tested R S) (hp : ¬ p.split) : Staged R S := by
  induction h with
  | done a => exact .done a
  | read f hf a _ ih => exact .read f hf a ih
  | check ok => exact (hp ok).elim

lemma weaken (h : Tested R S) (e : ∀ x y z, T x y z → R x y z) : Tested T S := by
  induction h generalizing T with
  | done a => exact .done (fun x y z h => a x y z (e x y z h))
  | read f hf a _ ih =>
    exact .read f hf (fun x y z h => a x y z (e x y z h))
      (ih fun x y z h => ⟨e x y z h.1,h.2⟩)
  | check ok f hf B E he c a _ ih =>
    exact .check ok f hf B E he (fun x y z h => c _ _ _ (e x y z h))
      (fun x y z h => a _ _ _ (e x y z h)) (ih fun x y z h => ⟨e x y z h.1,h.2⟩)

lemma trans (h : Tested R S) (e : Tested S T) : Tested R T := by
  induction h with
  | done a => exact e.weaken a
  | read f hf a _ ih => exact .read f hf a (ih e)
  | check ok f hf B E he c a _ ih => exact .check ok f hf B E he c a (ih e)

lemma mono (h : Tested R S) (e : ∀ x y z, S x y z → T x y z) : Tested R T :=
  h.trans (.done e)

lemma keep (h : Tested R S) (T : Weak X) :
    Tested (fun x y z => R x y z ∧ T x y z) (fun x y z => S x y z ∧ T x y z) := by
  induction h with
  | done a => exact .done (fun x y z h => ⟨a x y z h.1,h.2⟩)
  | read f hf a _ ih =>
    exact .read f hf (fun x y z h => a x y z h.1)
      (ih.weaken fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  | check ok f hf B E he c a _ ih =>
    exact .check ok f hf B E he (fun _ _ _ h => c _ _ _ h.1) (fun _ _ _ h => a _ _ _ h.1)
      (ih.weaken fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)

lemma map (h : Tested R S) {g : Y → X} (hg : Measurable g)
    (ha : ∀ x y, g (x+y) - g 0 = (g x - g 0) + (g y - g 0)) :
    Tested (fun x y z => R (g x) (g y) (g z)) (fun x y z => S (g x) (g y) (g z)) := by
  induction h with
  | done a => exact .done (fun _ _ _ => a _ _ _)
  | read f hf a _ ih => exact .read (f ∘ g) (hf.comp hg) (fun _ _ _ => a _ _ _) ih
  | check ok f hf B E he c a _ ih =>
    let F : Y →+ UnitAddCircle := AddMonoidHom.mk' (fun x => f (g x) - f (g 0))
      (fun x y => by simpa using congrArg f (ha x y))
    refine .check ok F ((hf.comp hg).sub measurable_const) B (g ⁻¹' E)
      (he.preimage hg) (fun _ _ _ => c _ _ _) ?_ (ih.weaken fun _ _ _ h =>
        ⟨h.1,fun hx => sub_left_inj.mp (h.2 hx)⟩)
    intro x y z h hx
    change (2^B : ℕ) • (f (g x) - f (g 0)) = (2^B : ℕ) • (f (g y) - f (g 0))
    rw [smul_sub,smul_sub,a _ _ _ h hx]

lemma hom (h : Tested R S) {g : Y → X} (hg : Measurable g)
    (ha : ∀ x y, g (x+y) = g x + g y) :
    Tested (fun x y z => R (g x) (g y) (g z)) (fun x y z => S (g x) (g y) (g z)) := by
  have hz : g 0 = 0 := map_zero (AddMonoidHom.mk' g ha)
  exact h.map hg fun _ _ => by simp [ha,hz]

lemma both (h : Tested R S) (h' : Tested R T) :
    Tested R (fun x y z => S x y z ∧ T x y z) := by
  have a := (h.keep R).weaken (T := R) (fun _ _ _ hr => ⟨hr,hr⟩)
  exact a.trans (((h'.keep S).weaken fun _ _ _ hr => hr.symm).mono fun _ _ _ hr => hr.symm)

lemma all {ι : Type} [Finite ι] {U : ι → Weak X} (h : ∀ i, Tested R (U i)) :
    Tested R (fun x y z => ∀ i, U i x y z) := by
  classical
  have aux (s : Finset ι) : Tested R (fun x y z => ∀ i ∈ s, U i x y z) := by
    induction s using Finset.induction_on with
    | empty => exact .done (by simp)
    | @insert i s hi ih => exact ((h i).both ih).mono (by simp)
  let := Fintype.ofFinite ι
  simpa using aux univ

lemma onSet {E : Set X}
    (hE : MeasurableSet E) (he : ∀ x y z, R x y z → (x ∈ E ↔ y ∈ E) ∧ (x ∈ E ↔ z ∈ E))
    (h : Tested (fun x y z => R x y z ∧ x ∈ E) S) :
    Tested R (fun x y z => x ∈ E → S x y z) := by
  suffices ∀ U, Tested U S → ∀ T : Weak X, (∀ x y z, T x y z → R x y z) →
      (∀ x y z, T x y z → x ∈ E → U x y z) →
      Tested T (fun x y z => x ∈ E → S x y z) from
    this _ h _ (fun _ _ _ => id) (fun _ _ _ ht hx => ⟨ht,hx⟩)
  clear h
  intro U hu
  induction hu with
  | done a => exact fun _ _ ht => .done fun x y z h hx => a _ _ _ (ht x y z h hx)
  | read f hf a _ ih =>
    intro T ht hm
    apply Tested.read (E.indicator f) (hf.indicator hE)
    · intro x y z h
      obtain ⟨hy,hz⟩ := he _ _ _ (ht _ _ _ h)
      by_cases hx : x ∈ E
      · simpa [Set.indicator_of_mem hx,Set.indicator_of_mem (hy.mp hx),
          Set.indicator_of_mem (hz.mp hx)] using a _ _ _ (hm _ _ _ h hx)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hy.mpr hx),
        Set.indicator_of_notMem (mt hz.mpr hx)]
    · apply ih _ (fun x y z h => ht _ _ _ h.1)
      rintro x y z ⟨h,hf'⟩ hx
      obtain ⟨hy,hz⟩ := he _ _ _ (ht _ _ _ h)
      refine ⟨hm x y z h hx,?_⟩
      simpa [Set.indicator_of_mem hx,Set.indicator_of_mem (hy.mp hx),
        Set.indicator_of_mem (hz.mp hx)] using hf'
  | check ok f hf B F hF c a _ ih =>
    intro T ht hm
    apply Tested.check ok f hf B (E ∩ F) (hE.inter hF)
    · intro x y z h
      obtain ⟨hy,hz⟩ := he _ _ _ (ht _ _ _ h)
      by_cases hx : x ∈ E
      · obtain ⟨b,d⟩ := c _ _ _ (hm _ _ _ h hx)
        simp [← hy,← hz,← b,← d]
      simp [← hy,← hz,hx]
    · exact fun _ _ _ h hx => a _ _ _ (hm _ _ _ h hx.1) hx.2
    · exact ih _ (fun _ _ _ h => ht _ _ _ h.1)
        (fun _ _ _ h hx => ⟨hm _ _ _ h.1 hx,fun hf => h.2 ⟨hx,hf⟩⟩)

end Tested

def Captures (q : ℕ) (E : Set X) :=
  Tested (inside E) (fun x y _ => q • x = q • y)

end
end Shannon
