module

public import Shannon.Trim

@[expose] public section

/-!
# Trimming potentials

For a measurable family of readings take a large compact subset
of the graph with respect to the pushforward measure. Projection
back to the first factor then gives continuity of all the readings.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory TopologicalSpace

lemma compact_readings {X Y : Type} [MeasureSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [LocallyCompactSpace X] [BorelSpace X]
    [IsFiniteMeasure (volume : Measure X)]
    [TopologicalSpace Y] [MeasurableSpace Y] [SecondCountableTopology Y]
    [T2Space Y] [LocallyCompactSpace Y] [BorelSpace Y]
    {E : Set X} (hE : MeasurableSet E) {f : X → Y} (hf : Measurable f)
    {r : ℝ} (hr : 0 ≤ r) (he : r < volume.real E) :
    ∃ K ⊆ E, IsCompact K ∧ ContinuousOn f K ∧ r < volume.real K := by
  let g := fun x => (x,f x)
  let S : Set (X × Y) := {p | p.1 ∈ E ∧ p.2 = f p.1}
  have hg : Measurable g := measurable_id.prodMk hf
  have hs : MeasurableSet S :=
    (hE.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd
      (hf.comp measurable_fst))
  have hm : ENNReal.ofReal r < volume.map g S := by
    rw [Measure.map_apply hg hs,show g ⁻¹' S = E by ext; simp [S,g]]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).mpr he
  obtain ⟨C,hC,hc,hm'⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hm
  have heq : g ⁻¹' C = Prod.fst '' C := by
    ext x
    refine ⟨fun h => ⟨g x,h,rfl⟩,?_⟩
    rintro ⟨⟨x,y⟩,hy,rfl⟩
    change (x,f x) ∈ C
    rwa [← show y = f x from (hC hy).2]
  rw [Measure.map_apply hg hc.measurableSet, heq,
    ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)] at hm'
  have hsub : Prod.fst '' C ⊆ E := image_subset_iff.mpr fun _ hp => (hC hp).1
  refine ⟨_,hsub,hc.image continuous_fst,continuousOn_iff_isClosed.mpr ?_,hm'⟩
  intro t ht
  refine ⟨_,((hc.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨⟨g x,⟨by change x ∈ g ⁻¹' C; rwa [heq],hx⟩,rfl⟩,hx'⟩
  · rintro ⟨⟨p,⟨hp,hpt⟩,rfl⟩,hx⟩
    exact ⟨by change f p.1 ∈ t; rw [← (hC hp).2]; exact hpt,hx⟩

variable {d q : ℕ} {E : Set (Torus d)} {f : Torus d → ℝ}

lemma Potential.mono (h : Potential q E f) {K} (hK : K ⊆ E) : Potential q K f :=
  fun _ hx _ hy _ hz => h (hK hx) (hK hy) (hK hz)

lemma Potential.gap (h : Potential q E f) (hc : IsCompact E) (hf : ContinuousOn f E)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x+z = y+y →
      η ≤ ‖q • (x-y)‖ → c ≤ f x + f z - 2*f y := by
  let S : Set (Torus d × Torus d × Torus d) := (E ×ˢ E ×ˢ E) ∩
    {t | t.1+t.2.2 = t.2.1+t.2.1 ∧ η ≤ ‖q • (t.1-t.2.1)‖}
  have hs : IsCompact S := by
    apply (hc.prod (hc.prod hc)).inter_right
    exact (isClosed_eq (f := fun t : Torus d × Torus d × Torus d => t.1+t.2.2)
      (g := fun t => t.2.1+t.2.1) (by fun_prop) (by fun_prop)).inter
        (isClosed_le continuous_const (show Continuous
          (fun t : Torus d × Torus d × Torus d => ‖q • (t.1-t.2.1)‖) by fun_prop))
  let g := fun t : Torus d × Torus d × Torus d => f t.1 + f t.2.2 - 2*f t.2.1
  have hg : ContinuousOn g S :=
    ((hf.comp continuous_fst.continuousOn (fun _ ht => ht.1.1)).add
      (hf.comp (continuous_snd.snd.continuousOn) (fun _ ht => ht.1.2.2))).sub
      (continuousOn_const.mul
        (hf.comp (continuous_snd.fst.continuousOn) (fun _ ht => ht.1.2.1)))
  rcases S.eq_empty_or_nonempty with he|hne
  · refine ⟨1,one_pos,fun x hx y hy z hz e he' => False.elim ?_⟩
    exact Set.notMem_empty _ (he ▸ (show (x,y,z) ∈ S from ⟨⟨hx,hy,hz⟩,e,he'⟩))
  obtain ⟨p,hp,hm⟩ := hs.exists_isMinOn hne hg
  refine ⟨g p,?_,fun x hx y hy z hz e hh => hm (show (x,y,z) ∈ S from ⟨⟨hx,hy,hz⟩,e,hh⟩)⟩
  apply sub_pos.mpr
  by_contra! hle
  have he := (h hp.1.1 hp.1.2.1 hp.1.2.2 hp.2.1).2 hle
  have ha := hp.2.2
  rw [smul_sub,he,sub_self,norm_zero] at ha
  exact hη.not_ge ha

end
end Shannon
