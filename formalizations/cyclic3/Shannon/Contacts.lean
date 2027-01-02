module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Shannon.Arms

/-!
# Contacts on the binary and symmetric sections

Maximize xᵖ yᑫ on the nonnegative unit ball. Testing the maximum in
direction (a,b), with renormalization by 1 + t P(a,b), gives precisely
the two coefficients needed for the certificate.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Set Filter Topology

structure Supports (P : ℝ → ℝ → ℝ) (h g : ℝ) : Prop where
  left : 0 ≤ h
  right : 0 ≤ g
  bound : ∀ {a b}, 0 ≤ a → 0 ≤ b → h*a + g*b ≤ P a b

structure Touch (P : ℝ → ℝ → ℝ) (p q x y : ℝ) : Prop where
  left : p ≤ x
  right : q ≤ y
  unit : P x y = 1
  support : Supports P (p/x) (q/y)

namespace Gauge
variable {P : ℝ → ℝ → ℝ} {p q x y : ℝ} (G : Gauge P)
include G

private lemma supporting (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (hx : 0 < x) (hy : 0 < y) (hu : P x y ≤ 1)
    (hm : ∀ u v, 0 < u → 0 < v → P u v ≤ 1 → u^p * v^q ≤ x^p * y^q) :
    Supports P (p/x) (q/y) := by
  refine ⟨by positivity, by positivity, ?_⟩
  intro a b ha hb
  have hc := ha.trans (G.left a b)
  let z (u v t : ℝ) := (u + t*v) / (1 + t*P a b)
  let f (t : ℝ) := p*Real.log (z x a t) + q*Real.log (z y b t)
  have hm' (t : ℝ) (ht : 0 < t) : f t ≤ f 0 := by
    have hd : 0 < 1 + t*P a b := by positivity
    have hz : P (z x a t) (z y b t) ≤ 1 := by
      apply (G.mix (u := x) (v := y) (a := a) (b := b)
        (r := 1 / (1 + t*P a b)) (s := t / (1 + t*P a b))
        (by positivity) (by positivity) ?_ ?_).trans
      · field_simp
        linarith
      all_goals unfold z; field_simp; linarith
    have h₁ : 0 < z x a t := by unfold z; positivity
    have h₂ : 0 < z y b t := by unfold z; positivity
    have h := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos h₁ p) (Real.rpow_pos_of_pos h₂ q)) (hm _ _ h₁ h₂ hz)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow h₁, Real.log_rpow h₂, Real.log_rpow hx, Real.log_rpow hy] at h
    simpa [f, z] using h
  have hd (u v : ℝ) (hu' : 0 < u) :
      HasDerivAt (fun t => Real.log (z u v t)) ((v-u*P a b)/u) 0 := by
    have d := (((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u).div
      (((hasDerivAt_id' (0 : ℝ)).mul_const (P a b)).const_add 1) (by norm_num)
    simpa [z] using d.log (by simpa using hu'.ne')
  have d : HasDerivAt f (p*((a-x*P a b)/x)+q*((b-y*P a b)/y)) 0 :=
    ((hd x a hx).const_mul p).add ((hd y b hy).const_mul q)
  have le : p*((a-x*P a b)/x)+q*((b-y*P a b)/y) ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      d.hasDerivWithinAt)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm' _ ht.1)) ht.1.le
  rw [show p*((a-x*P a b)/x)+q*((b-y*P a b)/y) =
    p/x*a+q/y*b-(p+q)*P a b by field_simp; ring, hs, one_mul] at le
  exact sub_nonpos.mp le

/-- Every strictly positive pair of frequencies has a normalized contact. -/
theorem contact (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) :
    ∃ x y, Touch P p q x y := by
  let K := Icc (0 : ℝ × ℝ) (1,1) ∩ {z | P z.1 z.2 ≤ 1}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le (G.continuous continuous_fst continuous_snd) continuous_const)
  have mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : P x y ≤ 1) : (x,y) ∈ K :=
    ⟨⟨⟨hx,hy⟩,(G.left _ _).trans e,(G.right _ _).trans e⟩, e⟩
  have h₀ := mem hp.le hq.le ((G.upper hp.le hq.le).trans_eq hs)
  let f (z : ℝ × ℝ) := z.1 ^ p * z.2 ^ q
  have hf : Continuous f := (continuous_fst.rpow_const fun _ => Or.inr hp.le).mul
    (continuous_snd.rpow_const fun _ => Or.inr hq.le)
  obtain ⟨⟨x,y⟩, ⟨⟨⟨hx,hy⟩,_⟩, hu⟩, hm⟩ := hk.exists_isMaxOn ⟨_,h₀⟩ hf.continuousOn
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h : 0 < x^p * y^q := lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos hp p) (Real.rpow_pos_of_pos hq q)) (hm h₀)
  have h₁ : 0 < x := hx.lt_of_ne fun e => by simp [← e, Real.zero_rpow hp.ne'] at h
  have h₂ : 0 < y := hy.lt_of_ne fun e => by simp [← e, Real.zero_rpow hq.ne'] at h
  have s := G.supporting hp hq hs h₁ h₂ hu (fun _ _ h k e => hm (mem h.le k.le e))
  refine ⟨x,y, ?_, ?_, le_antisymm hu ?_, s⟩
  · have h := s.bound zero_le_one (le_refl 0)
    simpa [G.zero_right zero_le_one, div_le_iff₀ h₁] using h
  · have h := s.bound (le_refl 0) zero_le_one
    simpa [G.zero_left zero_le_one, div_le_iff₀ h₂] using h
  · simpa [div_mul_cancel₀ _ h₁.ne', div_mul_cancel₀ _ h₂.ne', hs] using s.bound hx hy

end Gauge
end Shannon
