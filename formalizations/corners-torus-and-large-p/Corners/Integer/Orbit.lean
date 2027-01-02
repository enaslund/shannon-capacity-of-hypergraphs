module

public import Corners.Integer.Squares

/-! # Exact density and generic direction on the same orbit -/

@[expose] public section
noncomputable section
namespace Corners.Orbit
open MeasureTheory Filter Topology Finset TopologicalSpace
open scoped Classical

def boxInt (m : ℕ) := Icc (-(m:ℤ)) m
def window (A : Set (ℤ × ℤ)) (m : ℕ) :=
  (boxInt m ×ˢ boxInt m).filter (· ∈ A)

lemma box_card (m : ℕ) : (boxInt m).card = 2*m+1 := by rw [boxInt,Int.card_Icc]; omega

lemma window_mono (A : Set (ℤ × ℤ)) : Monotone (window A) := by
  intro i j hij
  have h : boxInt i ⊆ boxInt j := Icc_subset_Icc (by omega) (by omega)
  exact filter_subset_filter _ (product_subset_product h h)

variable {d : ℕ}
abbrev Seeds (d : ℕ) := Torus d × Torus d × Torus d

def X (r : ℤ) (ω : Seeds d) := ω.1 + r • ω.2.2
def Y (r : ℤ) (ω : Seeds d) := ω.2.1 + r • ω.2.2

local instance : BorelSpace (Seeds d) := Prod.borelSpace

local instance : Measure.IsAddHaarMeasure (volume : Measure (Seeds d)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Torus d)) volume

lemma joint : Joint (X (d := d)) Y := by
  intro r s t hst
  let e : Seeds d →+ Seeds d :=
    { toFun := fun ω => (X r ω,Y s ω,Y t ω)
      map_zero' := by simp [X,Y]
      map_add' := by intros; ext <;> simp [X,Y,smul_add] <;> abel }
  change MeasurePreserving (⇑e)
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun ω : Seeds d => (X r ω,Y s ω,Y t ω))
    unfold X Y
    fun_prop
  · rintro ⟨u,v,w⟩
    obtain ⟨a,ha⟩ := DivisibleBy.surjective_smul (Torus d) ℤ (sub_ne_zero.mpr hst) (v-w)
    change (s-t) • a = v-w at ha
    rw [sub_smul] at ha
    refine ⟨(u-r • a, v-s • a,a),Prod.ext (sub_add_cancel _ _) <|
      Prod.ext (sub_add_cancel _ _) ?_⟩
    change v-s • a+t • a = w
    rw [sub_add,ha,sub_sub_cancel]
  · simp

lemma reverse_joint : Joint (Y (d := d)) X := by
  let e : Seeds d →+ Seeds d :=
    { toFun := fun ω => (ω.2.1,ω.1,ω.2.2)
      map_zero' := rfl
      map_add' := by intros; rfl }
  have h : MeasurePreserving (⇑e) := by
    apply AddMonoidHom.measurePreserving
    · change Continuous (fun ω : Seeds d => (ω.2.1,ω.1,ω.2.2))
      fun_prop
    · exact fun ω => ⟨e ω,rfl⟩
    · simp
  intro r s t hst
  exact (joint r s t hst).comp h

def visit (S : Block d) (ω : Seeds d) := {z : ℤ × ℤ | (X z.1 ω,Y z.2 ω) ∈ S}

lemma sampled_eq (S : Block d) (ω : Seeds d) (m : ℕ) :
    sampled X Y S (boxInt m) ω = ((window (visit S ω) m).card:ℝ) / area m := by
  rw [sampled,window,← sum_boole,sum_product,box_card]
  simp only [visit,area,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rfl

theorem density {S : Block d} (h : MeasurableSet S) :
    ∀ᵐ ω, HasDensity (visit S ω) (volume.real S) := by
  have hv (m : ℕ) := variance joint reverse_joint h
    (show (boxInt m).Nonempty by rw [← card_pos,box_card]; omega)
  have hb (m : ℕ) (ω : Seeds d) : |sampled X Y S (boxInt m) ω - volume.real S| ≤ 1 := by
    have hle : ((window (visit S ω) m).card:ℝ) ≤ area m := by
      unfold area
      have hw := card_filter_le (boxInt m ×ˢ boxInt m) (· ∈ visit S ω)
      rw [card_product,box_card,← sq] at hw
      exact_mod_cast hw
    rw [sampled_eq]
    have hlo : 0 ≤ ((window (visit S ω) m).card:ℝ) / area m :=
      div_nonneg (by positivity) (area_pos m).le
    exact abs_le.mpr ⟨by linarith [show volume.real S ≤ 1 from measureReal_le_one],
      by linarith [(div_le_one (area_pos _)).mpr hle,show 0 ≤ volume.real S from measureReal_nonneg]⟩
  have he := on_squares (fun m => (hv m).1) hb (fun m => by simpa [box_card] using (hv m).2)
  filter_upwards [he] with ω hω
  simp_rw [sampled_eq] at hω
  exact interpolate (fun _ _ hij => Nat.cast_le.mpr (card_le_card (window_mono _ hij)))
    (by intros; positivity) hω

/-- A countable basis suffices to guarantee genericity, also after dilation. -/
theorem realization {S : Block d} (h : MeasurableSet S) {q : ℕ} (hq : 0 < q) :
    ∃ ω, HasDensity (visit S ω) (volume.real S) ∧
      DenseRange (fun j : ℤ => j • (q • ω.2.2)) := by
  obtain ⟨B,hB,hne,hb⟩ := exists_countable_basis (Torus d)
  have he : ∀ᵐ ω : Seeds d, ∀ U ∈ B,
      HasDensity (visit (U ×ˢ Set.univ) ω) (volume.real (U ×ˢ (Set.univ : Set (Torus d)))) :=
    (ae_ball_iff hB).mpr (fun _ hU => density ((hb.isOpen hU).measurableSet.prod .univ))
  obtain ⟨ω,hω,hd⟩ := ((density h).and he).exists
  refine ⟨ω,hω,?_⟩
  have hor : DenseRange (fun j : ℤ => X j ω) := by
    rw [DenseRange, dense_iff_inter_open]
    rintro U hU ⟨u,hu⟩
    obtain ⟨V,hV,_,hvu⟩ := hb.exists_subset_of_mem_open hu hU
    suffices ∃ j, X j ω ∈ V by
      obtain ⟨j,hj⟩ := this
      exact ⟨_,hvu hj,j,rfl⟩
    by_contra! hn
    have hp : 0 < volume.real V := ENNReal.toReal_pos
      ((hb.isOpen hV).measure_pos volume (Set.nonempty_iff_ne_empty.mpr
        (fun e => hne (e ▸ hV)))).ne' (measure_ne_top _ _)
    have hz : HasDensity (visit (V ×ˢ Set.univ) ω) 0 := by simp [HasDensity,visit,hn]
    have hvol : volume.real (V ×ˢ (Set.univ : Set (Torus d))) = volume.real V * volume.real (Set.univ : Set (Torus d)) :=
      measureReal_prod_prod _ _
    exact hp.ne (by simpa [hvol] using tendsto_nhds_unique hz (hd V hV))
  let g (x : Torus d) := q • (x - ω.1)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, ha⟩ := DivisibleBy.surjective_smul (Torus d) ℤ (show (q:ℤ) ≠ 0 by omega) y
    exact ⟨a + ω.1, by simpa [g] using ha⟩
  have ht := hg.denseRange.comp hor (show Continuous g by unfold g; fun_prop)
  simpa [Function.comp_def, g, X, smul_comm q] using ht

end Corners.Orbit
