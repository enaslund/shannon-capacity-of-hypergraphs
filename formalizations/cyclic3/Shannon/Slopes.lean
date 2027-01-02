module

public import Shannon.Arms
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Slope

/-!
# The two endpoint slopes

The binary marker gives a gain of at least a s (1−s) on the first
branch by subadditivity alone. First divide by a and send a to zero,
then divide by s and send s to zero.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology Set

namespace Gauge

def secants (P : ℝ → ℝ → ℝ) := {r | ∃ t : ℝ, 0 < t ∧ r = (P t 1 - 1) / t}
def endpoint (P : ℝ → ℝ → ℝ) := sInf (secants P)

variable {P : ℝ → ℝ → ℝ} (G : Gauge P)

private lemma inhabited (P : ℝ → ℝ → ℝ) : (secants P).Nonempty := ⟨_, 1, zero_lt_one, rfl⟩

include G

lemma endpoint_nonneg : 0 ≤ endpoint P := by
  refine le_csInf (inhabited P) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (G.right _ _)) ht.le

lemma endpoint_le {t : ℝ} (ht : 0 < t) : endpoint P ≤ (P t 1 - 1) / t := by
  refine csInf_le ?_ (show (P t 1 - 1) / t ∈ secants P from ⟨t, ht, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (G.right _ _)) hu.le

lemma endpoint_upper : endpoint P ≤ 1 := by
  have h := G.endpoint_le zero_lt_one
  rw [div_one] at h
  linarith [G.upper zero_le_one zero_le_one]

lemma support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : b + endpoint P * a ≤ P a b := by
  rcases hb.eq_or_lt with h|hb
  · subst b
    linarith [G.left a 0, mul_le_mul_of_nonneg_right G.endpoint_upper ha]
  rcases ha.eq_or_lt with h|ha
  · subst a
    simpa using G.right 0 b
  have h := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (div_pos ha hb)).mp (G.endpoint_le (div_pos ha hb))) hb.le
  rw [mul_left_comm, mul_div_cancel₀ _ hb.ne', mul_sub, ← G.scale hb.le, mul_one,
    mul_div_cancel₀ _ hb.ne'] at h
  linarith

lemma secant_mono {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    (P u 1 - 1) / u ≤ (P v 1 - 1) / v := by
  have hv := hu.trans_le h
  have e : P u 1 ≤ u / v * P v 1 + (1 - u / v) * P 0 1 := by
    apply G.mix (div_nonneg hu.le hv.le) (sub_nonneg.mpr ((div_le_one hv).mpr h))
    · simp [div_mul_cancel₀ _ hv.ne']
    · simp
  rw [G.zero_left zero_le_one] at e
  rw [div_le_div_iff₀ hu hv]
  field_simp at e
  linarith

lemma secant_limit :
    Tendsto (fun t => (P t 1 - 1) / t) (𝓝[>] 0) (𝓝 (endpoint P)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hx.trans_le (G.endpoint_le ht)
  · intro x hx
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := exists_lt_of_csInf_lt (inhabited P) hx
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    exact (G.secant_mono ht.1 ht.2.le).trans_lt e

lemma derivative : HasDerivWithinAt (fun t => P t 1) (endpoint P) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  convert G.secant_limit using 1
  funext t
  simp [slope_def_field, G.zero_left zero_le_one]

end Gauge

namespace Valuation

variable (V : Valuation)

lemma lam_support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a + V.lam * b ≤ V.B a b :=
  V.B_gauge.flip.support hb ha

lemma sig_support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : b + V.sig * a ≤ V.F a b :=
  V.F_gauge.support ha hb

lemma B_deriv : HasDerivWithinAt (V.B 1) V.lam (Ioi 0) 0 := V.B_gauge.flip.derivative
lemma F_deriv : HasDerivWithinAt (fun t => V.F t 1) V.sig (Ioi 0) 0 :=
  V.F_gauge.derivative

lemma sig_limit : Tendsto (fun t => (V.F t 1 - 1) / t) (𝓝[>] 0) (𝓝 V.sig) :=
  V.F_gauge.secant_limit

lemma lam_limit : Tendsto (fun t => (V.B 1 t - 1) / t) (𝓝[>] 0) (𝓝 V.lam) :=
  V.B_gauge.flip.secant_limit

/-- Test a linear form with exact intercept one. -/
lemma sig_test {x : ℝ} (h : ∀ a, 0 < a → 1 + a*x ≤ V.F a 1) : x ≤ V.sig := by
  refine ge_of_tendsto V.sig_limit ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (le_div_iff₀ ha).mpr (by linarith only [h a ha])

/-- Adding s times the extra weight in the second coordinate recovers
the scaled binary price. -/
private lemma gain {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    V.B 1 s + a*s*(1-s) ≤ V.B (1+a*s) s := by
  have G := V.B_gauge
  have h := G.subadd (1+a*s) s 0 (a*s*s)
  rw [G.zero_left (by positivity), add_zero, show s + a*s*s = (1+a*s)*s by ring] at h
  have eq := G.scale (show 0 ≤ 1+a*s by positivity) 1 s
  rw [mul_one] at eq
  rw [eq] at h
  linarith only [h, mul_le_mul_of_nonneg_left (G.left 1 s) (mul_nonneg ha hs)]

private lemma first_limit {s : ℝ} (hs : 0 < s) :
    s*(1-s)/2 ≤ V.sig * (V.B 1 s - 1) := by
  have h : V.sig + s*(1-s)/2 ≤ V.sig * V.B 1 s := by
    refine ge_of_tendsto (V.sig_limit.mul_const (V.B 1 s)) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    have he := (V.average _ _ _).trans (V.marker ha.le hs.le)
    have hp : 0 ≤ (V.B (1+a*s) s + V.B 1 s)/2 :=
      div_nonneg (add_nonneg (hs.le.trans (V.B_gauge.right _ _))
        (hs.le.trans (V.B_gauge.right _ _))) (by norm_num)
    have e := (V.sig_support ha.le hp).trans he
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [e, V.gain ha.le hs.le]
  linarith

theorem slope_product : 1 / 2 ≤ V.lam * V.sig := by
  have h : Tendsto (fun s : ℝ => (1-s)/2) (𝓝[>] 0) (𝓝 (1/2)) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hi).div_const 2
  apply le_of_tendsto_of_tendsto h (V.lam_limit.mul_const V.sig)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [V.first_limit hs]

lemma lam_bounds : 1 / 2 ≤ V.lam ∧ V.lam ≤ 1 := by
  have hs : V.sig ≤ 1 := V.F_gauge.endpoint_upper
  have hp : 0 ≤ V.lam := V.B_gauge.flip.endpoint_nonneg
  exact ⟨V.slope_product.trans (mul_le_of_le_one_right hp hs), V.B_gauge.flip.endpoint_upper⟩

lemma sig_bounds : 1 / 2 ≤ V.sig ∧ V.sig ≤ 1 := by
  have hp : 0 ≤ V.sig := V.F_gauge.endpoint_nonneg
  exact ⟨V.slope_product.trans (mul_le_of_le_one_left hp V.lam_bounds.2), V.F_gauge.endpoint_upper⟩

lemma lam_pos : 0 < V.lam := lt_of_lt_of_le (by norm_num) V.lam_bounds.1
lemma sig_pos : 0 < V.sig := lt_of_lt_of_le (by norm_num) V.sig_bounds.1

/-- Applying the two endpoint forms to the signed square. -/
lemma signed_floor : 2 + Real.sqrt 2 ≤ V.F 1 1 ^ 2 := by
  have h := (V.average _ _ _).trans V.signs_square
  have ha : V.B 2 1 ≤ V.F 2 1 := V.B_le_A _ _ _
  have hb := V.lam_support (a := 2) (b := 1) (by norm_num) zero_le_one
  have hp : 0 ≤ (V.F 2 1 + V.B 2 1)/2 := by
    linarith [V.F_gauge.left 2 1, V.B_gauge.left 2 1]
  have hm : Real.sqrt 2 ≤ V.lam + V.sig := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact add_nonneg V.lam_pos.le V.sig_pos.le
    · nlinarith [V.slope_product, sq_nonneg (V.lam - V.sig)]
  linarith only [ha, hb, hm, (V.sig_support zero_le_one hp).trans h]

end Valuation
end Shannon
