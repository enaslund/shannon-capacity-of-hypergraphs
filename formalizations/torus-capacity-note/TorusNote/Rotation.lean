module

public import TorusNote.Layer
public import Mathlib.Probability.StrongLaw

@[expose] public section

/-!
## Density on a random affine orbit

The affine orbit with random origin and direction is pairwise independent.
Etemadi's strong law therefore gives the exact symmetric density, even for
sets whose boundary has positive measure.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

@[simp] theorem mem_window {A : Set ℤ} {m : ℕ} {z : ℤ} :
    z ∈ window A m ↔ (-(m:ℤ) ≤ z ∧ z ≤ m) ∧ z ∈ A := by
  classical
  simp [window]

variable {n : ℕ}

def orbit (r : ℤ) : Torus n × Torus n →+ Torus n where
  toFun ω := ω.1 + r • ω.2
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel

lemma orbit_apply (r : ℤ) (ω : Torus n × Torus n) : orbit r ω = ω.1 + r • ω.2 := rfl

private theorem pair_haar : Measure.IsAddHaarMeasure (volume : Measure (Torus n × Torus n)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Torus n)) volume

theorem orbit_preserves (r : ℤ) : MeasurePreserving (orbit (n := n) r) := by
  have := pair_haar (n := n)
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun w : Torus n × Torus n => w.1 + r • w.2)
    fun_prop
  · intro x
    exact ⟨(x,0), by simp [orbit_apply]⟩
  · simp

theorem orbit_indep {i j : ℤ} (hij : i ≠ j) :
    IndepFun (orbit (n := n) i) (orbit j) volume := by
  have := pair_haar (n := n)
  rw [indepFun_iff_map_prod_eq_prod_map_map (orbit_preserves i).measurable.aemeasurable
    (orbit_preserves j).measurable.aemeasurable, (orbit_preserves i).map_eq, (orbit_preserves j).map_eq]
  suffices MeasurePreserving ((orbit (n := n) i).prod (orbit j)) by exact this.map_eq
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun w : Torus n × Torus n => (w.1+i • w.2,w.1+j • w.2))
    fun_prop
  · rintro ⟨x,y⟩
    let a := DivisibleBy.div (x-y) (i-j)
    have e : i • a - j • a = x-y := by
      rw [← sub_smul]
      exact DivisibleBy.div_cancel _ (sub_ne_zero.mpr hij)
    refine ⟨(x - i • a, a), Prod.ext (sub_add_cancel _ _) ?_⟩
    change x - i • a + j • a = y
    calc
      _ = x - (i • a - j • a) := by abel
      _ = y := by rw [e, sub_sub_cancel]
  · simp

private def zigzag (i : ℕ) : ℤ :=
  if i % 2 = 0 then ↑(i/2) else -((i/2 : ℕ) : ℤ) - 1

private theorem zigzag_injective : Function.Injective zigzag := by
  intro i j h
  unfold zigzag at h
  split_ifs at h <;> omega

private theorem zigzag_image (m : ℕ) :
    (Finset.range (2*m+1)).image zigzag = Finset.Icc (-(m:ℤ)) m := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    unfold zigzag
    split <;> omega
  · rw [Finset.card_image_of_injective _ zigzag_injective, Finset.card_range, Int.card_Icc]
    omega

theorem orbit_density {P : Set (Torus n)} (hP : MeasurableSet P) :
    ∀ᵐ ω : Torus n × Torus n, HasDensity {j | orbit j ω ∈ P} (volume.real P) := by
  classical
  let X (i : ℕ) := (P.indicator (1 : Torus n → ℝ)) ∘ (orbit (zigzag i))
  have hm : Measurable (P.indicator (1 : Torus n → ℝ)) :=
    (measurable_const (a := (1 : ℝ))).indicator hP
  have hi : X 0 = ((orbit (zigzag 0)) ⁻¹' P).indicator 1 := by
    ext
    simp [X, Set.indicator]
  have hh : Integrable (X 0) := by
    rw [hi]
    exact (integrable_const (1 : ℝ)).indicator ((orbit_preserves _).measurable hP)
  have he : (∫ ω, X 0 ω) = volume.real P := by
    rw [hi, integral_indicator_one ((orbit_preserves _).measurable hP)]
    exact (orbit_preserves _).measureReal_preimage hP.nullMeasurableSet
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) volume volume := by
    have h : IdentDistrib (orbit (n := n) (zigzag i)) (orbit (zigzag 0)) volume volume :=
      ⟨(orbit_preserves _).measurable.aemeasurable, (orbit_preserves _).measurable.aemeasurable,
       (orbit_preserves _).map_eq.trans (orbit_preserves _).map_eq.symm⟩
    exact h.comp hm
  have hs := strong_law_ae_real X hh (fun i j hij =>
    (orbit_indep (zigzag_injective.ne hij)).comp hm hm) hid
  rw [he] at hs
  filter_upwards [hs] with ω hω
  have ht : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro m; dsimp; omega) tendsto_id
  apply (hω.comp ht).congr'
  filter_upwards with m
  simp only [Function.comp_apply, X, Set.indicator, Pi.one_apply, window, Set.mem_ofPred_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← zigzag_image]
  rw [← Finset.sum_boole, Finset.sum_image zigzag_injective.injOn]

theorem orbit_dense (n : ℕ) :
    ∀ᵐ ω : Torus n × Torus n, DenseRange (fun j : ℤ => orbit j ω) := by
  obtain ⟨B,hB,hne,hb⟩ := exists_countable_basis (Torus n)
  have h : ∀ᵐ ω : Torus n × Torus n, ∀ U ∈ B, HasDensity {j | orbit j ω ∈ U} (volume.real U) :=
    (ae_ball_iff hB).mpr (fun _ hU => orbit_density (hb.isOpen hU).measurableSet)
  filter_upwards [h] with ω hω
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨u,hu⟩
  obtain ⟨V,hV,_,hvu⟩ := hb.exists_subset_of_mem_open hu hU
  suffices ∃ j, orbit j ω ∈ V by
    obtain ⟨j,hj⟩ := this
    exact ⟨_,hvu hj,j,rfl⟩
  by_contra! he
  have hp : 0 < volume.real V := ENNReal.toReal_pos
    ((hb.isOpen hV).measure_pos volume (Set.nonempty_iff_ne_empty.mpr
      (fun e => hne (e ▸ hV)))).ne' (measure_ne_top _ _)
  have hz : HasDensity {j | orbit j ω ∈ V} 0 := by
    simp [HasDensity, window, he]
  exact hp.ne (tendsto_nhds_unique hz (hω V hV))

theorem orbit_example {P : Set (Torus n)} {q : ℕ} {δ : ℝ}
    (hP : MeasurableSet P) (hq : 0 < q) (hs : SmallSteps q δ P) :
    ∃ (A : Set ℤ) (θ : Torus n), HasDensity A (volume.real P) ∧ Generic θ ∧ StepBound A θ δ := by
  obtain ⟨ω,hw,hd⟩ := ((orbit_density hP).and (orbit_dense n)).exists
  refine ⟨_, q • ω.2, hw, ?_, ?_⟩
  · let g : Torus n → Torus n := fun x => q • (x - ω.1)
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨a, ha⟩ := DivisibleBy.surjective_smul (Torus n) ℤ (show (q:ℤ) ≠ 0 by omega) y
      refine ⟨a + ω.1, ?_⟩
      simpa [g] using ha
    have ht := hg.denseRange.comp hd (show Continuous g by unfold g; fun_prop)
    simpa [Generic, Function.comp_def, g, orbit_apply, smul_comm q] using ht
  · intro j r hx hy hz
    have h := hs hz hy hx (by simp only [orbit_apply,add_smul,sub_smul]; abel)
    simpa [orbit_apply,add_smul, smul_comm q,add_assoc] using h

/-- The polynomial loss from slicing and the bounded cost of padding are
absorbed by the slack in the base. -/
lemma eventual_shell_bound {a b C δ : ℝ} (hb : 0 < b) (hba : b < a)
    (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ)/δ^2) * b^n ≤ C * a^n := by
  have ha := hb.trans hba
  have hr : 0 ≤ b/a := by positivity
  have hl : b/a < 1 := (div_lt_one ha).mpr hba
  have ht : Tendsto (fun n : ℕ => (1 + (n : ℝ)/δ^2) * (b/a)^n) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hl).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hl).div_const (δ^2))
    simp only [zero_div, add_zero, pow_one] at hh
    exact hh.congr' (Eventually.of_forall (fun n => by ring))
  filter_upwards [ht.eventually (gt_mem_nhds hC)] with n hn
  rw [div_pow, ← mul_div_assoc] at hn
  exact (div_le_iff₀ (pow_pos ha n)).mp hn.le

theorem admissible_cT : Admissible cT := by
  refine ⟨⟨cT_pos.le,cT_le_one⟩, ?_⟩
  intro δ hδ hd
  obtain ⟨a,hb,ha⟩ := exists_between (sub_lt_self cT hδ)
  have hp := sub_pos.mpr hd
  obtain ⟨q,C,hq,hC,hs⟩ := shells (hp.trans hb) ha
  filter_upwards [eventual_shell_bound (δ := δ) hp hb hC] with n hn
  obtain ⟨P,hP,hv,hstep⟩ := hs n δ hδ
  obtain ⟨A,θ,hA,hg,he⟩ := orbit_example hP hq hstep
  exact ⟨A,θ,_,hA,le_of_mul_le_mul_left (hn.trans hv) (by positivity),hg,he⟩

end TorusNote
