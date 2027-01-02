module

public import Corners.Transfer.Approximate
public import Corners.Products

/-! # Imposing the closed phase constraints -/

public section
noncomputable section
namespace Corners.Transfer
open MeasureTheory Set Filter Topology Metric

variable {A : Type} [Fintype A] {d : ℕ} {ε : ℝ}

/-- Outside a single small set, closeness to any prescribed closed set
forces membership in that set. -/
lemma closed_control [Nonempty A] {D : A → Set (Torus d)}
    (hc : ∀ a, IsClosed (D a)) (hε : 0 < ε) :
    ∃ (ρ : ℝ) (B : Set (Torus d)), 0 < ρ ∧ MeasurableSet B ∧ volume.real B ≤ ε ∧
      ∀ a x y, x ∉ B → y ∈ D a → dist x y < ρ → x ∈ D a := by
  let δ := ε / Fintype.card A
  have hd : 0 < δ := by unfold δ; positivity
  have he (a : A) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume.real (thickening r (D a) \ D a) ≤ δ := by
    have h := tendsto_measure_thickening_of_isClosed (μ := volume)
      ⟨1,one_pos,measure_ne_top _ _⟩ (hc a)
    have k := (ENNReal.tendsto_toReal (measure_ne_top _ (D a))).comp h
    filter_upwards [self_mem_nhdsWithin,k.eventually (gt_mem_nhds
      (lt_add_of_pos_right _ hd))] with r hr h
    rw [measureReal_sdiff (self_subset_thickening hr _) (hc a).measurableSet]
    exact sub_le_iff_le_add'.mpr (le_of_lt h)
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (eventually_all.mpr he)).exists
  let U (a) := thickening r (D a) \ D a
  refine ⟨r,⋃ a, U a,hr,MeasurableSet.iUnion fun a =>
    isOpen_thickening.measurableSet.diff (hc a).measurableSet,?_,?_⟩
  · apply (measureReal_iUnion_fintype_le U).trans
    apply (Finset.sum_le_sum fun a _ => h a).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold δ
    exact (mul_div_cancel₀ _ (by positivity)).le
  · intro a x y hx hy hxy
    exact by_contra fun he => hx (mem_iUnion.mpr ⟨a,mem_thickening_iff.mpr ⟨y,hy,hxy⟩,he⟩)

/-- Each of the three translated phases has the Haar distribution. -/
lemma remove_bad {B : Set (Torus d)} (hm : MeasurableSet B) {q : ℕ} (hq : 0 < q)
    (ξ ζ : Torus d) {S : Block d} (hs : MeasurableSet S) :
    ∃ T ⊆ S, MeasurableSet T ∧ volume.real S - 3 * volume.real B ≤ volume.real T ∧
      ∀ x y, (x,y) ∈ T → ξ + q • x ∉ B ∧ ζ + q • y ∉ B ∧ ξ + ζ + q • (x+y) ∉ B := by
  let f (u : Torus d) (x : Torus d) := u + q • x
  have hf (u) : MeasurePreserving (f u) :=
    (measurePreserving_add_left volume u).comp (Product.scale d hq)
  let A : Block d := (fun z => f ξ z.1) ⁻¹' B
  let C : Block d := (fun z => f ζ z.2) ⁻¹' B
  let D : Block d := (fun z => f (ξ+ζ) (z.1+z.2)) ⁻¹' B
  have hp : MeasurePreserving (fun z : Torus d × Torus d => z.1+z.2) :=
    measurePreserving_fst.comp (measurePreserving_add_prod volume volume)
  have h (g : Torus d × Torus d → Torus d) (h : MeasurePreserving g) :
      MeasurableSet (g ⁻¹' B) ∧ volume.real (g ⁻¹' B) = volume.real B :=
    ⟨hm.preimage h.measurable,h.measureReal_preimage hm.nullMeasurableSet⟩
  have ha := h (fun z => f ξ z.1) ((hf _).comp measurePreserving_fst)
  have hc := h (fun z => f ζ z.2) ((hf _).comp measurePreserving_snd)
  have hd := h (fun z => f (ξ+ζ) (z.1+z.2)) ((hf _).comp hp)
  let U := A ∪ C ∪ D
  refine ⟨S \ U,sdiff_subset,hs.diff ((ha.1.union hc.1).union hd.1),?_,?_⟩
  · have hU : volume.real U ≤ 3 * volume.real B := by
      apply (measureReal_union_le _ _).trans
      apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
      change volume.real A + volume.real C + volume.real D ≤ _
      unfold A C D
      rw [ha.2,hc.2,hd.2]
      linarith
    have hS := (measureReal_mono (μ := volume) (show S ⊆ S \ U ∪ U from
      fun z hz => or_iff_not_imp_right.mpr fun e => ⟨hz,e⟩)).trans (measureReal_union_le _ _)
    linarith
  · exact fun _ _ hz => ⟨fun h => hz.2 (.inl (.inl h)),fun h => hz.2 (.inl (.inr h)),
      fun h => hz.2 (.inr h)⟩

end Corners.Transfer
