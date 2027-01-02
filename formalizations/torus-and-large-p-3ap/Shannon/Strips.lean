module

public import Shannon.Fibers

@[expose] public section

/-!
# Splitting an alphabet by a common measurement

Only the index of a piece has to be determined. Its unresolved
coordinates, including both preimages of a doubling, can still be used.
-/

namespace Shannon
open MeasureTheory Set Alphabet
noncomputable section
variable [regime : Policy] {A : Alphabet} {ι : Type} [Fintype ι]

theorem Prices.parts {Y : Type} (V : Prices) (K : ι → Set A) (hm : ∀ i, MeasurableSet (K i))
    (f : A → Y)
    (hr : Staged (inside (⋃ i, K i)) (fun x y z => f x = f y ∧ f y = f z))
    (hd : ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, f x = f y → i = j) :
    ∑ i, V.pay A (K i) ≤ V.pay A (⋃ i, K i) := by
  let D (i) := A.cut (K i)
  let B := A.cut (⋃ i, K i)
  suffices ∑ i, (1:ℝ) * V.val (D i) ≤ V.val B by simpa [D,B,pay] using this
  apply V.compare _ _ _ (fun _ => zero_le_one)
  intro X
  apply sum_bound (fun i => D i ⊗ₐ X) _ (fun _ => zero_le_one)
  intro k s S ht hs
  let T : ι → Set (A × X) := fun i => S i
  let g (x : A × X) := (multiplier k) • x.1
  have hg : Measurable g := (A.expand k).measurable.comp measurable_fst
  have hK (i) (x) (h : x ∈ T i) : g x ∈ K i := by
    have a : g x ∈ (A.cut (K i)).support := ((ht i).2.1 x h).1
    rwa [cut_support (hm i)] at a
  let U := ⋃ i, T i
  have hu (x) (h : x ∈ U) : g x ∈ ⋃ i, K i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hK _ _ hi⟩
  have hi {x y} (hy : y ∈ U) {i} (hx : x ∈ T i) (he : f (g x) = f (g y)) : y ∈ T i := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact (hd i j _ (hK _ _ hx) _ (hK _ _ hj) he).symm ▸ hj
  let R : Weak (A × X) := fun x y z => inside U x y z ∧ f (g x) = f (g y) ∧ f (g y) = f (g z)
  have h : Tested (inside U) R := by
    apply Staged.tested
    apply (Staged.done fun _ _ _ => id).both
    apply (hr.map hg).weaken
    rintro x y z ⟨hx,hy,hz,he⟩
    exact ⟨hu _ hx,hu _ hy,hu _ hz,by
      unfold g
      rw [←smul_add,←smul_add]
      exact congrArg ((multiplier k) • ·) (congrArg Prod.fst he)⟩
  have h' (i) : Tested R (fun x y _ => x ∈ T i → (multiplier s) • x = (multiplier s) • y) := by
    apply Tested.onSet (ht i).1
    · intro x y z r
      exact ⟨⟨fun hx => hi r.1.2.1 hx r.2.1,fun hy => hi r.1.1 hy r.2.1.symm⟩,
        ⟨fun hx => hi r.1.2.2.1 hx (r.2.1.trans r.2.2),
          fun hz => hi r.1.1 hz (r.2.1.trans r.2.2).symm⟩⟩
    apply Tested.weaken (hs i)
    rintro x y z ⟨r,hx⟩
    exact ⟨hx,hi r.1.2.1 hx r.2.1,hi r.1.2.2.1 hx (r.2.1.trans r.2.2),r.1.2.2.2⟩
  have ha : (B ⊗ₐ X).Accepts k U := by
    refine ⟨MeasurableSet.iUnion (fun i => (ht i).1),?_,s,?_⟩
    · intro x hx
      refine ⟨?_,?_⟩
      · unfold B
        rw [cut_support (MeasurableSet.iUnion hm)]
        exact hu _ hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ((ht i).2.1 x hi).2
    apply h.trans
    apply ((Tested.done fun _ _ _ => id).both (Tested.all h')).mono
    rintro x y z ⟨r,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp r.1.1
    exact h i hi
  have hdis : Pairwise (Function.onFun Disjoint T) := by
    intro i j hne
    exact disjoint_left.mpr fun x hx hy => hne (hd _ _ _ (hK _ _ hx) _ (hK _ _ hy) rfl)
  have h₁ := measureReal_iUnion_fintype (μ := volume) hdis (fun i => (ht i).1)
  simp only [one_mul]
  exact h₁.ge.trans ha.le

theorem Prices.strips (V : Prices) (K : ι → Set A) (hm : ∀ i, MeasurableSet (K i))
    (f : A → ℝ) (hf : Measurable f)
    (hr : ∀ x y z, inside (⋃ i, K i) x y z → 2*f y ≤ f x + f z)
    (hd : ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, f x = f y → i = j) :
    ∑ i, V.pay A (K i) ≤ V.pay A (⋃ i, K i) := by
  apply V.parts K hm f _ hd
  exact (Staged.measure f hf hr).mono fun _ _ _ h => h.2

end
end Shannon
