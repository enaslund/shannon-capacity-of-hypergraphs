module

public import Shannon.Bundle

@[expose] public section

/-!
# A single inequality for both regimes

Integrate a reading of a letter twice around the circle. In the
joint regime the two sections must be valued together. In the
other regime each takes its own price.
-/

namespace Shannon.Budget
noncomputable section
open Set MeasureTheory Filter Topology Alphabet intervalIntegral
open scoped Classical
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  (T : Budget X) [regime : Policy] (V : Prices)
  {K : Set (UnitAddCircle × X)}

def paired (E F : Set X) :=
  if regime.split then T.gain V E + T.gain V F else T.both V E F

lemma paired_mono {E F A B : Set X} (he : IsOpen E) (hf : IsOpen F)
    (ha : IsOpen A) (hb : IsOpen B) (h : E ⊆ A) (k : F ⊆ B) :
    T.paired V E F ≤ T.paired V A B := by
  unfold paired
  split
  · exact add_le_add (T.mono V he ha h) (T.mono V hf hb k)
  exact T.both_mono V he hf ha hb h k

lemma paired_same {E : Set X} (he : IsOpen E) : 2*T.gain V E ≤ T.paired V E E := by
  unfold paired
  split
  · rw [two_mul]
  exact T.both_same V he

lemma paired_one {E F A : Set X} (he : IsOpen E) (hf : IsOpen F)
    (ha : IsOpen A) (h : A ⊆ E ∨ A ⊆ F) : T.gain V A ≤ T.paired V E F := by
  unfold paired
  split
  · rcases h with h|h
    · exact (T.mono V ha he h).trans (le_add_of_nonneg_right (T.bounds V hf).1)
    exact (T.mono V ha hf h).trans (le_add_of_nonneg_left (T.bounds V he).1)
  exact T.both_one V he hf ha h

lemma paired_nonneg {E F : Set X} (he : IsOpen E) (hf : IsOpen F) : 0 ≤ T.paired V E F :=
  (T.bounds V he).1.trans (T.paired_one V he hf he (.inl Subset.rfl))

omit [CompactSpace X] [AddCommGroup X] regime in
lemma slice_open (hk : IsOpen K) (u) : IsOpen (Prod.mk u ⁻¹' K) :=
  hk.preimage (continuous_const.prodMk continuous_id)

def density (K : Set (UnitAddCircle × X)) (r : ℝ) :=
  T.gain V (Prod.mk (angle r) ⁻¹' K)

lemma density_int (hk : IsOpen K) (l u : ℝ) :
    IntervalIntegrable (T.density V K) volume l u := by
  rw [intervalIntegrable_iff,uIoc]
  exact Integrable.of_bound ((T.gain_meas V hk).comp angle_cont.measurable).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      have h := T.bounds V (slice_open hk (angle x))
      exact (Real.norm_of_nonneg h.1).le.trans h.2)

lemma read_band (hk : IsOpen K) (g : UnitAddCircle → ℝ) (hg : Measurable g)
    (hc : ∀ x y z, inside K x y z →
      2*g y.1 ≤ g x.1 + g z.1 ∧ (g x.1=g y.1 → x.1=y.1))
    {l u : ℝ} (h : l ≤ u) (hu : u ≤ l+2) :
    (∫ x in l..u, T.density V K x) ≤ 2*V.val full*T.withLetter.gain V K := by
  have hi := T.read V hk g hg (p := 0) (.inr rfl)
    (fun x y z a => ⟨(hc x y z a).1,fun he => congrArg _ ((hc x y z a).2 he)⟩)
  rw [angle_integral l] at hi
  refine le_trans (integral_mono_interval le_rfl h hu ?_ (T.density_int V hk _ _)) ?_
  · exact Eventually.of_forall fun x => (T.bounds V (slice_open hk _)).1
  unfold density
  linarith

def pairPrice (K : Set (UnitAddCircle × X)) (r : ℝ) :=
  T.paired V (Prod.mk (angle r) ⁻¹' K) (Prod.mk (angle (r+1)) ⁻¹' K)

lemma pairPrice_int (hk : IsOpen K) (l u : ℝ) :
    IntervalIntegrable (T.pairPrice V K) volume l u := by
  unfold pairPrice paired
  by_cases ok : regime.split
  · simp only [ite_eq_left ok]
    apply (T.density_int V hk l u).add
    simpa only [add_sub_cancel_right,density] using (T.density_int V hk (l+1) (u+1)).comp_add_right 1
  simp only [ite_eq_right ok,← T.uniform_zero V K]
  exact T.uniform_integrable V hk _ _ _

theorem pair_read [IsTopologicalAddGroup X] (hk : IsOpen K)
    (g : UnitAddCircle → ℝ) (hg : Measurable g) (l : ℝ)
    (hc : ∀ x y z, inside K x y z → 2*g y.1 ≤ g x.1 + g z.1 ∧
      (g x.1=g y.1 → (2:ℕ) • x.1=(2:ℕ) • y.1))
    (hv : ∀ t ∈ Ioo l (l+1), g (angle t) = 2*(t-l) ∧ g (angle (t+1)) = 2*(t-l)) :
    (∫ t in l..l+1, T.pairPrice V K t) ≤ 2*V.val full*T.withLetter.gain V K := by
  unfold pairPrice paired
  by_cases ok : regime.split
  · have hi := T.read V hk g hg (p := 1) (.inl ok) hc
    rw [angle_integral l] at hi
    simp only [ite_eq_left ok]
    change (∫ t in l..l+1, T.density V K t + T.density V K (t+1)) ≤ _
    have h₁ := T.density_int V hk l (l+1)
    have h₂ := T.density_int V hk (l+1) (l+1+1)
    have h₃ := h₂.comp_add_right 1
    rw [add_sub_cancel_right,add_sub_cancel_right] at h₃
    rw [integral_add h₁ h₃,integral_comp_add_right,
      integral_add_adjacent_intervals h₁ h₂,show l+1+1 = l+2 by ring]
    unfold density
    linarith
  simp only [ite_eq_right ok]
  exact T.folded V hk g hg l (fun x y z a => (hc x y z a).1) hv

end
end Shannon.Budget
