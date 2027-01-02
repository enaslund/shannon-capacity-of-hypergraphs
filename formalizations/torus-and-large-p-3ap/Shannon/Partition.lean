module

public import Shannon.Reading

@[expose] public section

/-!
# Partitioning according to a reading

The reading need only determine the piece, even if individual letters
in that piece cannot subsequently be distinguished.
-/

namespace Shannon
noncomputable section
open Alphabet MeasureTheory Set Filter Topology
variable [regime : Policy] {ι : Type} [Fintype ι] {A : Alphabet}

theorem Prices.partition (V : Prices) {U : Set A} {E : ι → Set A}
    (hu : MeasurableSet U) (he : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Function.onFun Disjoint E))
    (hs : ∀ i, E i ⊆ U)
    (hr : Tested (inside (⋃ i, E i)) fun x y z =>
      ∀ i, (x ∈ E i ↔ y ∈ E i) ∧ (x ∈ E i ↔ z ∈ E i)) :
    ∑ i, V.pay A (E i) ≤ V.pay A U := by
  suffices h : ∑ i, 1 * V.val (A.cut (E i)) ≤ V.val (A.cut U) by simpa [Prices.pay] using h
  apply V.compare _ (fun i => A.cut (E i)) _ (fun _ => zero_le_one)
  intro X
  apply sum_bound _ _ (fun _ => zero_le_one)
  intro k n T ht hx
  let W (i : ι) : Set (A × X) := T i
  let f : A × X → A := fun t => (multiplier k) • t.1
  have hm : Measurable f := (A.expand k).measurable.comp measurable_fst
  have hf (i : ι) (x) (h : x ∈ W i) : f x ∈ E i := by
    have a : f x ∈ (A.cut (E i)).support := ((ht i).2.1 _ h).1
    rwa [cut_support (he i)] at a
  have hw (i : ι) : MeasurableSet (W i) := (ht i).1
  have hj : Pairwise (Function.onFun Disjoint W) := fun i j h =>
    disjoint_left.mpr fun x a b => disjoint_left.mp (hd h) (hf _ x a) (hf _ x b)
  let K := ⋃ i, W i
  have hp {x} (h : x ∈ K) (i) : x ∈ W i ↔ f x ∈ E i := by
    refine ⟨hf i x,fun hi => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hij : i = j := by by_contra h; exact disjoint_left.mp (hd h) hi (hf j x hj)
    rwa [hij]
  have hp' {x} (h : x ∈ K) : f x ∈ ⋃ i, E i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hf i x hi⟩
  have hc : (A.cut U ⊗ₐ X).Accepts k K := by
    refine ⟨MeasurableSet.iUnion hw,?_,n,?_⟩
    · intro x h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨by rw [cut_support hu]; exact hs i (hf i x hi),((ht i).2.1 _ hi).2⟩
    let R : Weak (A × X) := fun x y z =>
      inside K x y z ∧ ∀ i, (x ∈ W i ↔ y ∈ W i) ∧ (x ∈ W i ↔ z ∈ W i)
    have a : Tested (inside K) R := by
      apply ((Tested.done fun _ _ _ => id).both
        (Tested.weaken (hr.hom hm (fun x y => smul_add _ x.1 y.1)) ?_)).mono
      · rintro x y z ⟨h,h'⟩
        exact ⟨h,fun i => by rw [hp h.1,hp h.2.1,hp h.2.2.1]; exact h' i⟩
      · rintro x y z ⟨a,b,c,e⟩
        refine ⟨hp' a,hp' b,hp' c,?_⟩
        unfold f
        rw [←smul_add,←smul_add]
        exact congrArg ((multiplier k) • ·) (congrArg Prod.fst e)
    let Q : ι → Weak (A × X) := fun i x y _ =>
      x ∈ W i → (multiplier n) • x = (multiplier n) • y
    have q (i : ι) : Tested R (Q i) := by
      apply Tested.onSet (hw i) (fun _ _ _ h => h.2 i)
      exact (hx i).weaken fun _ _ _ h =>
        ⟨h.2,(h.1.2 i).1.mp h.2,(h.1.2 i).2.mp h.2,h.1.1.2.2.2⟩
    apply a.trans
    apply ((Tested.done fun _ _ _ => id).both (Tested.all q)).mono
    rintro x y z ⟨h,g⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.1.1
    exact g i hi
  simp only [one_mul]
  convert hc.le using 1
  exact (measureReal_iUnion_fintype (μ := volume) hj hw).symm

namespace Budget
variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [CompactSpace X]
  (T : Budget X) (V : Prices)

lemma ordered_pieces {U : Set (UnitAddCircle × X)} (ho : IsOpen U)
    (g : UnitAddCircle → ℝ) (hg : Measurable g)
    (hc : ∀ x y z, inside U x y z → 2*g y.1 ≤ g x.1 + g z.1)
    {P : ι → Set ℝ} (hp : Pairwise (Function.onFun Disjoint P))
    {E : ι → Set (UnitAddCircle × X)} (he : ∀ i, IsOpen (E i))
    (hs : ∀ i, E i ⊆ U) (ha : ∀ i x, x ∈ E i → g x.1 ∈ P i) :
    ∑ i, (add Box.letter T).gain V (E i) ≤ (add Box.letter T).gain V U := by
  let B := add Box.letter T
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ (fun i _ => B.limit V (he i))) (B.limit V ho)
  refine Eventually.of_forall fun n => ?_
  let K := B.inner U n
  let W (i) := B.inner (E i) n
  have sub (i) : W i ⊆ K := fun _ h a b => hs i (h a b)
  have hmem (i) (x) (h : x ∈ W i) : g x.1 ∈ P i := by
    obtain ⟨a,rfl⟩ := B.onto n x
    exact ha i a (h _ rfl)
  have hj : Pairwise (Function.onFun Disjoint W) :=
    fun i j h => disjoint_left.mpr fun x a b =>
      disjoint_left.mp (hp h) (hmem _ x a) (hmem _ x b)
  have iff {x} (h : x ∈ ⋃ i, W i) (i) : x ∈ W i ↔ g x.1 ∈ P i := by
    refine ⟨hmem i x,fun hi => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hij : i = j := by by_contra h; exact disjoint_left.mp (hp h) hi (hmem _ x hj)
    rwa [hij]
  have hu := iUnion_subset sub
  simp only [step,Prices.share,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ ((B.block n).pos V).le
  apply V.partition (B.inner_open ho _).measurableSet (fun i => (B.inner_open (he i) _).measurableSet) hj sub
  apply Staged.tested
  apply (Staged.measure (fun x : UnitAddCircle × T.block n => g x.1)
    (hg.comp measurable_fst) ?_).mono
  · rintro x y z ⟨h,h₁,h₂⟩ i
    rw [iff h.1,iff h.2.1,iff h.2.2.1,h₁,h₂]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · rintro x y z ⟨h₁,h₂,h₃,h⟩
    apply T.lift (R := fun x y z => 2*g y ≤ g x + g z) n hc x y z
    rw [←T.tube_eq Box.letter]
    exact ⟨hu h₁,hu h₂,hu h₃,h⟩

end Budget
end
end Shannon
