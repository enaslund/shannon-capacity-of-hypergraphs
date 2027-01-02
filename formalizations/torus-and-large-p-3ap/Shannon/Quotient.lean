module

public import Shannon.Values

@[expose] public section

/-! # The block upper bound averaged over a translated grid -/

namespace Shannon
open MeasureTheory Finset Set
noncomputable section

variable {p d : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma integrable_charge (V : Valuation) {E : Set (Torus d)} (he : MeasurableSet E) :
    Integrable (fun t => V.Vset (grid (m := p) t ⁻¹' E)) := by
  classical
  let U (s : Set (Fin d → ZMod p)) := {t | grid t ⁻¹' E = s}
  have hu (s) : MeasurableSet (U s) := by
    simp only [U,Set.ext_iff,Set.mem_preimage,ofPred_forall]
    apply MeasurableSet.iInter
    intro x
    apply MeasurableSet.iff
    · exact he.preimage (show Measurable (fun t : Torus d => grid t x) from
        Measurable.of_eval fun i => (measurable_pi_apply (X := fun _ : Fin d => UnitAddCircle) i).const_add
          (ZMod.toAddCircle (x i)))
    by_cases hx : x ∈ s <;> simp [hx]
  have e : (fun t => V.Vset (grid (m := p) t ⁻¹' E)) =
      fun t => ∑ s, (U s).indicator (fun _ => V.Vset s) t := by
    ext t
    simp [U,Set.indicator]
  rw [e]
  exact integrable_finsetSum _ fun s _ => (integrable_const _).indicator (hu s)

theorem quotient_average (V : Valuation) (hT : V.val (cyclic p) = capacity (P p))
    (E : ι → Set (Torus d)) (he : ∀ i, MeasurableSet (E i))
    (h : ∀ᵐ t : Torus d ∂volume, ∃ r : ι → ℕ, ∀ i j k,
      ∀ x ∈ grid (m := p) t ⁻¹' E i, ∀ y ∈ grid t ⁻¹' E j, ∀ z ∈ grid t ⁻¹' E k,
        x + z = y + y → r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) :
    (∫ t : Torus d, (∑ i, V.Vset (grid (m := p) t ⁻¹' E i)) / (p : ℝ) ^ d) ≤
      (capacity (P p) / p) ^ d := by
  have hg := integrable_finsetSum univ fun i _ => integrable_charge (p := p) V (he i)
  have hi := integral_mono_ae (hg.div_const ((p:ℝ)^d))
    (integrable_const ((capacity (P p) / p) ^ d)) (h.mono fun t ⟨r,hr⟩ =>
      (quotient_upper V hT (fun i => grid (m := p) t ⁻¹' E i) r hr).1)
  simpa using hi

end
end Shannon
