module

public import TorusNote.Cyclic
public import TorusNote.Section

@[expose] public section

/-!
## Averaging integer translates

The group modulus may be much larger than the interval. Averaging only
over [-i-R,i+R] recovers the density in the original interval. Here R
depends on the finitely many characters and the requested tolerance,
and is fixed as i tends to infinity.
-/

noncomputable section
namespace TorusNote
open Model Shannon Finset Filter MeasureTheory
open scoped Topology BigOperators Classical

variable {n : ℕ}

def sectionSet (A : Finset ℤ) (U : ℤ → Set (Torus n)) (b : ℤ) :=
  ⋃ a ∈ A, U (a-b)

lemma section_measurable {A : Finset ℤ} {U : ℤ → Set (Torus n)}
    (hU : ∀ j, MeasurableSet (U j)) (b : ℤ) : MeasurableSet (sectionSet A U b) :=
  MeasurableSet.biUnion A.countable_toSet fun _ _ => hU _

lemma average_translate {A : Finset ℤ} {U : ℤ → Set (Torus n)} {i R : ℕ}
    (hA : A ⊆ Icc (-(i:ℤ)) i) (hU : ∀ j, MeasurableSet (U j))
    (hc : ∀ t, ∃ j ∈ Icc (-(R:ℤ)) R, t ∈ U j) :
    ∃ b : ℤ, (A.card:ℝ) ≤ (2*((i:ℝ)+R)+1) * volume.real (sectionSet A U b) := by
  let B := Icc (-((i:ℤ)+R)) ((i:ℤ)+R)
  let F (b) := (sectionSet A U b).indicator (1 : Torus n → ℝ)
  have hint (b) (_ : b ∈ B) : Integrable (F b) :=
    (integrable_const _).indicator (section_measurable hU b)
  have hpoint (t : Torus n) : (A.card:ℝ) ≤ ∑ b ∈ B, F b t := by
    obtain ⟨j,hj,ht⟩ := hc t
    have hsub : A.image (· - j) ⊆ B := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      have h := mem_Icc.mp (hA ha)
      rw [mem_Icc] at hj ⊢
      omega
    have he : ∑ b ∈ A.image (· - j), F b t = A.card := by
      rw [sum_image (fun a _ b _ h => by omega)]
      have hm (a) (ha : a ∈ A) : t ∈ sectionSet A U (a-j) :=
        Set.mem_iUnion₂.mpr ⟨a,ha,by simpa using ht⟩
      rw [sum_congr rfl (fun a ha => Set.indicator_of_mem (hm a ha) (1 : Torus n → ℝ))]
      simp
    apply le_trans he.symm.le
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro b _ _
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hmean := integral_mono (integrable_const _) (integrable_finsetSum B hint) hpoint
  rw [integral_const, probReal_univ, one_smul,integral_finsetSum B hint] at hmean
  have hne : B.Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  obtain ⟨b,_,hb⟩ := exists_max_image B (fun b => volume.real (sectionSet A U b)) hne
  refine ⟨b,hmean.trans ?_⟩
  have he (a : ℤ) : (∫ t, F a t) = volume.real (sectionSet A U a) :=
    integral_indicator_one (section_measurable hU a)
  simp_rw [he]
  apply (sum_le_sum hb).trans_eq
  have hcard : B.card = 2*(i+R)+1 := by rw [Int.card_Icc]; omega
  rw [sum_const,hcard,nsmul_eq_mul]
  push_cast
  rfl

variable {D : Model} {s : Finset D.Freq} {θ : Torus n}

/-- The generator of a joint finite list of frequencies converges along
the ultrafilter, even when the frequencies were chosen by regularity. -/
lemma phase_limit (s : Finset D.Freq) :
    ∃ γ : UnitAddTorus s, Tendsto (fun i => proj s i 1) (along : Filter ℕ) (𝓝 γ) := by
  obtain ⟨γ,_,hγ⟩ := (isCompact_univ (X := UnitAddTorus s)).ultrafilter_le_nhds
    (along.map (fun i => proj s i 1)) (by simp)
  exact ⟨γ,hγ⟩

lemma phase_cover {γ : UnitAddTorus s} {L : Torus n →+ UnitAddTorus s}
    (hγ : Tendsto (fun i => proj s i 1) (along : Filter ℕ) (𝓝 γ)) (hL : Continuous L)
    (h : ∀ t, Respects γ (L t)) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℕ, ∀ᶠ i in (along : Filter ℕ), ∀ t, ∃ j ∈ Icc (-(R:ℤ)) R,
      ‖proj s i j - L t‖ < a := by
  obtain ⟨R,hR⟩ := section_cover hL h (half_pos ha)
  refine ⟨R,?_⟩
  have ht (j : ℤ) : ∀ᶠ i in (along : Filter ℕ), ‖proj s i j - j • γ‖ < a/2 := by
    have hh : Tendsto (fun i => proj s i j) (along : Filter ℕ) (𝓝 (j • γ)) := by
      convert hγ.const_smul j using 1
      funext i
      rw [← map_zsmul,zsmul_eq_mul,mul_one]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hh).eventually (gt_mem_nhds (half_pos ha))
  filter_upwards [(eventually_all_finset (Icc (-(R:ℤ)) R)).mpr (fun j _ => ht j)]
    with i hi
  intro t
  obtain ⟨j,hj,hjt⟩ := hR t
  refine ⟨j,hj,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (j • γ) _).trans_lt
    ((add_lt_add (hi j hj) hjt).trans_eq (add_halves a))

end TorusNote
