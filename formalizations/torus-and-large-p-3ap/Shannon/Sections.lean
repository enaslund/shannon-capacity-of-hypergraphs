module

public import Shannon.Fibers

@[expose] public section

/-!
# Integrating a continuum of sections

Approximation by compact subsets works even though no continuity
is assumed of a value function. The estimate for removing a small
exceptional set is uniform in the auxiliary factor.
-/

namespace Shannon
noncomputable section
open MeasureTheory Set Alphabet TopologicalSpace Filter

variable [regime : Policy] {A B : Alphabet}

lemma Alphabet.remove {E F : Set B} (he : MeasurableSet E) (hf : MeasurableSet F)
    (X : Alphabet) :
    (B.cut E ⊗ₐ X).value ≤ (B.cut F ⊗ₐ X).value + volume.real (E \ F) * X.value := by
  have hu := upper_prod (B.cut (E \ F)) X
  rw [vol,cut_support (he.diff hf)] at hu
  refine le_trans ?_ (add_le_add (le_refl _) hu)
  apply bound
  rintro k U ⟨hu,ht,n,hr⟩
  let f : B × X → B := fun x => (multiplier k) • x.1
  have hm : MeasurableSet (f ⁻¹' F) := hf.preimage ((B.expand k).measurable.comp measurable_fst)
  have hx (x : B × X) (h : x ∈ U) : f x ∈ E ∧ (multiplier k) • x.2 ∈ X.support := by
    have a := (ht x h).1
    rw [cut_support he] at a
    exact ⟨a,(ht x h).2⟩
  have a : (B.cut F ⊗ₐ X).Accepts k (U ∩ f ⁻¹' F) :=
    ⟨hu.inter hm,fun x h => ⟨by rw [cut_support hf]; exact h.2,(hx x h.1).2⟩,
      n,Tested.weaken hr (fun _ _ _ h => ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2⟩)⟩
  have b : (B.cut (E \ F) ⊗ₐ X).Accepts k (U \ f ⁻¹' F) :=
    ⟨hu.diff hm,fun x h => ⟨by rw [cut_support (he.diff hf)]; exact ⟨(hx x h.1).1,h.2⟩,
      (hx x h.1).2⟩,n,Tested.weaken hr (fun _ _ _ h => ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2⟩)⟩
  apply le_trans _ (add_le_add a.le b.le)
  rw [measureReal_inter_add_sdiff hm]

namespace Prices
variable (V : Prices)

lemma pay_upper {E : Set A} (he : MeasurableSet E) :
    V.pay A E ≤ volume.real E := by
  have h := (V.bounds (A.cut E)).2
  rw [vol,cut_support he] at h
  exact h

lemma weighted {D C : Alphabet} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ X : Alphabet, r * (D ⊗ₐ X).value ≤ (C ⊗ₐ X).value) :
    r * V.val D ≤ V.val C := by
  simpa using V.compare (ι := Unit) C (fun _ => D) (fun _ => r) (fun _ => hr) (by simpa using h)

lemma pay_compact [TopologicalSpace B] [OpensMeasurableSpace B] [T2Space B]
    [Measure.InnerRegularCompactLTTop (volume : Measure B)]
    {E : Set B} (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F ⊆ E, IsCompact F ∧ V.pay B E - ε < V.pay B F := by
  by_cases h : 0 < (B.cut E).value
  · let δ := min (ε/2) (1/2)
    have hp : 0 < δ := by unfold δ; positivity
    have hd : δ ≤ 1/2 := min_le_right _ _
    obtain ⟨F,hs,hf,hh⟩ := he.exists_isCompact_sdiff_lt (measure_ne_top volume E)
      (ENNReal.ofReal_pos.mpr (mul_pos hp h)).ne'
    have ht := ENNReal.toReal_lt_of_lt_ofReal hh
    have hj : (1-δ) * V.val (B.cut E) ≤ V.val (B.cut F) := by
      apply V.weighted (by linarith)
      intro X
      have ha := Alphabet.remove he hf.measurableSet X
      have hb := mul_le_mul_of_nonneg_left (lower_prod (B.cut E) X) hp.le
      have hc : volume.real (E \ F) ≤ δ * (B.cut E).value := ht.le
      have hd := mul_le_mul_of_nonneg_right hc (nonneg X)
      linarith
    refine ⟨F,hs,hf,lt_of_lt_of_le ?_ hj⟩
    have h1 : V.pay B E ≤ 1 := (V.pay_upper he).trans measureReal_le_one
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    change _ < (1-δ)*V.pay B E
    linarith [show δ ≤ ε/2 from min_le_left _ _]
  · have hu : V.val (B.cut E) ≤ V.val (B.cut ∅) := by
      apply V.mono
      intro X
      rw [zero_left h]
      exact nonneg _
    exact ⟨∅,empty_subset _,isCompact_empty,(sub_lt_self _ hε).trans_le hu⟩

theorem countable {Y : Type} [MeasurableSpace Y] {g : A → Y} (hg : Measurable g)
    {K : Set (A × B)} (hk : MeasurableSet K) {p : ℕ}
    (hr : Tested (inside K) fun x y z =>
      (2^p : ℕ) • x.1 = (2^p : ℕ) • y.1 ∧ g x.1 = g y.1 ∧ g x.1 = g z.1)
    {f : Y → ℝ} (hf : Measurable f) (hi : Integrable (f ∘ g))
    (P : ℕ → Set Y) (F : ℕ → Set B) (hp : ∀ i, MeasurableSet (P i))
    (he : ∀ i, MeasurableSet (F i)) (hc : ∀ i, (g ⁻¹' P i) ×ˢ F i ⊆ K)
    (h : ∀ y, ∃ i, y ∈ P i ∧ f y ≤ V.pay B (F i)) :
    (∫ x, f (g x)) ≤ V.pay (A ⊗ₐ B) K := by
  let U (i : ℕ) := P i ∩ {y | f y ≤ V.pay B (F i)}
  let D (i : ℕ) := g ⁻¹' disjointed U i
  have hm (i) : MeasurableSet (D i) := (MeasurableSet.disjointed
    (fun i => (hp i).inter (measurableSet_le hf measurable_const)) i).preimage hg
  have hd : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ e => Disjoint.preimage g (disjoint_disjointed U e)
  have ha : ⋃ i, D i = univ := by
    unfold D
    rw [← preimage_iUnion,iUnion_disjointed]
    exact eq_univ_of_forall (fun x => mem_iUnion.mpr (h (g x)))
  have hsum := hasSum_integral_iUnion hm hd (hi.integrableOn)
  rw [ha,setIntegral_univ] at hsum
  apply le_of_tendsto hsum
  apply Eventually.of_forall
  intro s
  rw [← Finset.sum_attach]
  let I := fun i : s => D i.val
  have hp' : Pairwise (Function.onFun Disjoint I) :=
    fun i j e => hd (fun h => e (Subtype.ext h))
  have hr' : Alphabet.Reads K I p := hr.mono fun x y z h => ⟨smul_of_dvd (dyadic_dvd p) h.1,fun i => by
    simp only [I,D,mem_preimage,h.2.1,h.2.2.symm,and_self]⟩
  have hc' (i : s) : I i ×ˢ (F i.val) ⊆ K :=
    fun _ h => hc _ ⟨(disjointed_subset U _ h.1).1,h.2⟩
  apply le_trans _ (V.rectangles (P := I) (F := fun i => F i.val) hk (fun i => hm i.val) (fun i => he i.val) hp' hc' hr')
  apply Finset.sum_le_sum
  intro i _
  have hh := setIntegral_mono_on hi.integrableOn
    (integrable_const (V.pay B (F i.val))).integrableOn (hm i.val)
    (fun _ h => (disjointed_subset U _ h).2)
  rwa [setIntegral_const, smul_eq_mul] at hh

theorem integrateTests {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    [TopologicalSpace B] [OpensMeasurableSpace B] [T2Space B]
    [Measure.InnerRegularCompactLTTop (volume : Measure B)]
    {g : A → Y} (hg : Measurable g) {K : Set (A × B)} (hk : MeasurableSet K) {p : ℕ}
    (hr : Tested (inside K) fun x y z =>
      (2^p : ℕ) • x.1 = (2^p : ℕ) • y.1 ∧ g x.1 = g y.1 ∧ g x.1 = g z.1)
    {W : Set (Y × B)} (ho : IsOpen W) (hs : ∀ x b, (g x,b) ∈ W → (x,b) ∈ K)
    {f : Y → ℝ} (hf : Measurable f) (hi : Integrable (f ∘ g))
    (h : ∀ y, f y ≤ V.pay B (Prod.mk y ⁻¹' W)) :
    (∫ x, f (g x)) ≤ V.pay (A ⊗ₐ B) K := by
  obtain ⟨P,hP⟩ := (countable_countableBasis Y).exists_eq_range (by
    obtain ⟨b,hb,_⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
      (mem_univ (g 0)) isOpen_univ
    exact ⟨b,hb⟩)
  have hp (i) : MeasurableSet (P i) := (isOpen_of_mem_countableBasis
    (by rw [hP]; exact mem_range_self i)).measurableSet
  let F := fun i => interior {b : B | ∀ y ∈ P i, (y,b) ∈ W}
  apply le_of_forall_pos_le_add
  intro ε hε
  erw [← sub_le_iff_le_add,← show (∫ _x : A, ε) = ε by simp,← integral_sub hi (integrable_const _)]
  apply V.countable hg hk hr (f := fun y => f y - ε) (hf.sub measurable_const)
    (hi.sub (integrable_const _)) P F hp (fun _ => isOpen_interior.measurableSet)
    (fun _ x hx => hs _ _ (interior_subset hx.2 _ hx.1))
  intro y
  have he : MeasurableSet (Prod.mk y ⁻¹' W) :=
    (ho.preimage (continuous_const.prodMk continuous_id)).measurableSet
  obtain ⟨D,hd,hk',hv⟩ := V.pay_compact he hε
  obtain ⟨u,v,hu,hv',hy,hdv,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := y)) hk'
    ho (by rintro ⟨y',b⟩ ⟨rfl,hb⟩; exact hd hb)
  obtain ⟨t,ht,hy',htu⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
    (hy (mem_singleton _)) hu
  rw [hP] at ht
  obtain ⟨i,rfl⟩ := ht
  refine ⟨i,hy', (sub_le_sub (h y) (le_refl ε)).trans (hv.le.trans
    (V.pay_mono hk'.measurableSet isOpen_interior.measurableSet ?_))⟩
  exact hdv.trans (interior_maximal (fun _ h _ h' => huv ⟨htu h',h⟩) hv')

theorem integrate {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    [TopologicalSpace B] [OpensMeasurableSpace B] [T2Space B]
    [Measure.InnerRegularCompactLTTop (volume : Measure B)]
    {g : A → Y} (hg : Measurable g) {K : Set (A × B)} (hk : MeasurableSet K) {p : ℕ}
    (hr : Staged (inside K) fun x y z =>
      (2^p : ℕ) • x.1 = (2^p : ℕ) • y.1 ∧ g x.1 = g y.1 ∧ g x.1 = g z.1)
    {W : Set (Y × B)} (ho : IsOpen W) (hs : ∀ x b, (g x,b) ∈ W → (x,b) ∈ K)
    {f : Y → ℝ} (hf : Measurable f) (hi : Integrable (f ∘ g))
    (h : ∀ y, f y ≤ V.pay B (Prod.mk y ⁻¹' W)) :
    (∫ x, f (g x)) ≤ V.pay (A ⊗ₐ B) K :=
  V.integrateTests hg hk hr.tested ho hs hf hi h

end Prices
end
end Shannon
