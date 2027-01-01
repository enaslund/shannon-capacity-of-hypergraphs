module

public import TorusNote.Constant
public import TorusNote.Equivalence
public import TorusNote.Examples

@[expose] public section

/-!
# Torus capacity for three-term arithmetic progressions

The project uses the definition of Shannon.cT from the companion library.
This file gives its vector formulation, identifies the integer maximum,
and writes both bounds using the actual Roth numbers. The results concern
the inequalities in the note. No conjectural equality is assumed.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory Filter
open scoped Topology

theorem lifting_iff {d q : ℕ} {S : Set (Torus d)} :
    Lifts q S ↔ LiftCondition q S := by
  simp only [LiftCondition,two_smul]
  exact ⟨fun h _ hx _ hy _ hz e => funext (h hx hy hz e),
    fun h x hx y hy z hz e i => congrFun (h x hx y hy z hz e) i⟩

theorem canonical_definition : cT = torusCapacity := by
  unfold cT torusRates torusCapacity rate
  simp_rw [lifting_iff]

/-- Passing to the completed Haar measure leaves every achievable rate unchanged. -/
theorem completed_rates :
    torusRates = {a : ℝ | ∃ (d q : ℕ) (S : Set (Torus d)), 0 < d ∧ 0 < q ∧
      NullMeasurableSet S volume ∧ Lifts q S ∧ a = rate S} := by
  ext a
  constructor
  · rintro ⟨d,q,S,hd,hq,hS,h,rfl⟩
    exact ⟨d,q,S,hd,hq,hS.nullMeasurableSet,h,rfl⟩
  · rintro ⟨d,q,S,hd,hq,hS,h,rfl⟩
    obtain ⟨T,hT,hm,he⟩ := hS.exists_measurable_subset_ae_eq
    refine ⟨d,q,T,hd,hq,hm,fun _ hx _ hy _ hz => h (hT hx) (hT hy) (hT hz),?_⟩
    rw [measureReal_congr he]
    rfl

theorem inner_limit {p : ℕ} (hp : p.Prime) :
    Tendsto (fieldTerm p) atTop (𝓝 (normalized p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply (normalized_growth p).congr'
  filter_upwards with n
  simp only [fieldTerm, dite_eq_left hp.ne_zero]

theorem finite_field_limits :
    cT ≤ liminf (fun p => limUnder atTop (fieldTerm p)) throughPrimes ∧
    liminf (fun p => limUnder atTop (fieldTerm p)) throughPrimes ≤ Jinf := by
  have he : ∀ᶠ p in throughPrimes, limUnder atTop (fieldTerm p) = normalized p :=
    ev_prime.mono fun _ hp => (inner_limit hp).limUnder_eq
  rw [liminf_congr he]
  exact prime_bounds

theorem JInfinity_eq : JInfinity = Jinf := Jinf_formula.symm

/-- All assertions in the Mathlib-only statement file, proved together. -/
theorem main_results : Results where
  equivalence := canonical_definition ▸ equivalence
  converse hn hδ hd hA hθ hs := canonical_definition ▸ single_example hn hδ hd hA hθ hs
  half := canonical_definition ▸ half_le_cT
  odd hq hm h := odd_multiplier hq hm (lifting_iff.mpr h)
  finite_field hd hm h hc k := finite_field_bound hd hm (lifting_iff.mpr h) hc k
  inner_limit _ hp := ⟨_,inner_limit hp⟩
  prime_bounds := by rw [← canonical_definition,JInfinity_eq]; exact finite_field_limits
  digits := JInfinity_eq.symm ▸ Jinf_digits
  finite_integer hd hq hm h hk hN := finite_integer_bound hd hq hm (lifting_iff.mpr h) hk hN
  behrend _ hε := canonical_definition ▸ behrend_eventually hε
  limsup_bound := canonical_definition ▸ integer_limsup

end TorusNote
