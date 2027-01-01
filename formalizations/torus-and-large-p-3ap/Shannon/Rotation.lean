module

public import Shannon.Equidistribution
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Integer rotations

Pass from a compact subset to an open neighborhood with the same
step exclusion. A continuous cutoff and interval rounding then give
a set of integers of actual density on any prescribed dense rotation.
-/

namespace Shannon
noncomputable section
open MeasureTheory Set Filter Topology

def RotationSet {n : ℕ} (θ : Torus n) (δ : ℝ) (A : Set ℤ) : Prop :=
  ∀ j r : ℤ, j-r ∈ A → j ∈ A → j+r ∈ A → ‖r • θ‖ < δ

def IntegerRate (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < R → ∀ᶠ n in atTop,
    ∃ (θ : Torus n) (A : Set ℤ) (b : ℝ),
      Generic θ ∧ HasDensity A b ∧ (R-δ)^n ≤ b ∧ RotationSet θ δ A

variable {n q : ℕ} {K : Set (Torus n)} {δ : ℝ}

lemma SmallSteps.thicken (h : SmallSteps q δ K) (hc : IsCompact K) :
    ∃ U ⊇ K, IsOpen U ∧ SmallSteps q δ U := by
  let bad : Set (Torus n × Torus n × Torus n) :=
    {p | p.1 + p.2.2 = p.2.1 + p.2.1} ∩ {p | δ ≤ ‖q • (p.1-p.2.1)‖}
  have hb : IsClosed bad := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hK : K ×ˢ K ×ˢ K ⊆ badᶜ := fun p hp b =>
    (h hp.1 hp.2.1 hp.2.2 b.1).not_ge b.2
  obtain ⟨u,v,hu,hv,hu',hv',h₁⟩ := generalized_tube_lemma hc (hc.prod hc) hb.isOpen_compl hK
  obtain ⟨s,t,hs,ht,hs',ht',h₂⟩ := generalized_tube_lemma hc hc hv hv'
  refine ⟨u ∩ s ∩ t,subset_inter (subset_inter hu' hs') ht',(hu.inter hs).inter ht,?_⟩
  intro x hx y hy z hz he
  exact lt_of_not_ge fun hn => h₁ (show (x,y,z) ∈ u ×ˢ v from
    ⟨hx.1.1,h₂ ⟨hy.1.2,hz.2⟩⟩) ⟨he,hn⟩

theorem SmallSteps.rotate (h : SmallSteps q δ K) (hK : MeasurableSet K) (hq : 0 < q)
    {b : ℝ} (hb : 0 ≤ b) (hv : b < volume.real K) (θ : Torus n) (ht : Generic θ) :
    ∃ (A : Set ℤ) (a : ℝ), HasDensity A a ∧ b ≤ a ∧ RotationSet θ δ A := by
  obtain ⟨C,hC,hc,hv'⟩ := hK.exists_lt_isCompact_of_ne_top (measure_ne_top _ _)
    ((ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).mpr hv)
  have h' : SmallSteps q δ C := fun _ hx _ hy _ hz => h (hC hx) (hC hy) (hC hz)
  obtain ⟨U,hU,hu,hs⟩ := h'.thicken hc
  obtain ⟨f,h₀,h₁,hf⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hc.isClosed
    (Set.disjoint_left.mpr (fun _ hx hy => hx (hU hy)))
  obtain ⟨α,hα,hq'⟩ := ht.root hq
  obtain ⟨A,hA,ha⟩ := Density.round_density (fun i => hf (i • α))
    (Density.orbit_avg hα f.continuous hf)
  refine ⟨A,_,hA,?_,?_⟩
  · have hlow : b < volume.real C :=
      (ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top _ _)).mp hv'
    apply hlow.le.trans
    rw [← integral_indicator_one hc.measurableSet]
    apply integral_mono ((integrable_const _).indicator hc.measurableSet)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx,h₁ hx]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact (hf x).1
  · have hu' (i : ℤ) (hi : i ∈ A) : i • α ∈ U := by
      by_contra hn
      exact (ha _ hi).ne' (h₀ hn)
    intro j r hl hm hr
    have he := hs (hu' _ hr) (hu' _ hm) (hu' _ hl) (by rw [add_smul,sub_smul]; abel)
    rwa [add_smul,add_sub_cancel_left,smul_comm,hq'] at he

lemma layer_cost {a b C δ : ℝ} (hb : 0 ≤ b) (h : b < a) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (1+n/δ^2) * b^n < C * a^n := by
  have ha := hb.trans_lt h
  have h₀ := div_nonneg hb ha.le
  have h₁ := (div_lt_one ha).mpr h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).add
    ((tendsto_self_mul_const_pow_of_lt_one h₀ h₁).div_const (δ^2))
  rw [zero_div,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hC)] with n hn
  rw [← div_lt_iff₀ (pow_pos ha n),mul_div_assoc,← div_pow]
  apply lt_of_eq_of_lt _ hn
  ring

theorem rotations {R : ℝ} (h : R ≤ cT) (hδ : 0 < δ) (hδ' : δ < R) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Torus n, Generic θ →
      ∃ (A : Set ℤ) (b : ℝ), HasDensity A b ∧ (R-δ)^n ≤ b ∧ RotationSet θ δ A := by
  have hp := sub_pos.mpr hδ'
  obtain ⟨a,ha,ha'⟩ := exists_between (show R-δ < cT by linarith)
  obtain ⟨q,C,hq,hC,hs⟩ := shells (hp.trans ha) ha'
  filter_upwards [layer_cost (δ := δ) hp.le ha hC] with n hn
  intro θ ht
  obtain ⟨K,hK,hv,hh⟩ := hs n δ hδ
  exact hh.rotate hK hq (by positivity) (lt_of_mul_lt_mul_left (hn.trans_le hv)
    (by positivity)) θ ht

theorem integer_rate {R : ℝ} (h : R ≤ cT) : IntegerRate R := by
  intro δ hδ hδ'
  filter_upwards [rotations h hδ hδ'] with n hn
  obtain ⟨θ,hθ⟩ := exists_generic n
  obtain ⟨A,b,ha,hb,hr⟩ := hn θ hθ
  exact ⟨θ,A,b,hθ,ha,hb,hr⟩

end
end Shannon
