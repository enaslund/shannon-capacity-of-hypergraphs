module

public import Shannon.States
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A limiting parity update

Use B(x,y) ≥ x + λ y at every split. A position of unnormalized
weights (1,h/λ) sends (Y,Z) to (Y + h(Z+δ/λ), Z + hY). The two
eigenvalues are 1±h. Its true cost is B(1,h/λ) = 1+h+o(h).
-/

@[expose] public section
noncomputable section
namespace Shannon.Parity
open Filter Topology

namespace Flow

def left (t u a y z : ℝ) := (t+u)/2*y + (t-u)/2*(z+a)
def right (t u a y z : ℝ) := (t-u)/2*y + (t+u)/2*z + ((t+u)/2-1)*a

variable {V : Valuation} {δ y z h : ℝ}

def cost (V : Valuation) (h : ℝ) := V.B 1 (h / V.lam)

lemma small (s : State V δ y z) (hh : 0 ≤ h) :
    State V (δ / cost V h) ((y + h*(z+δ/V.lam)) / cost V h)
      ((z+h*y) / cost V h) := by
  have hp := V.lam_pos
  have hc : 0 < cost V h := zero_lt_one.trans_le (V.B_gauge.left _ _)
  let d := (cost V h)⁻¹
  let e := d * (h/V.lam)
  have hd : 0 ≤ d := (inv_pos.mpr hc).le
  have he : 0 ≤ e := mul_nonneg hd (div_nonneg hh hp.le)
  have H : V.B d e ≤ 1 := by
    have k := V.B_gauge.scale hd 1 (h/V.lam)
    rw [mul_one, show d * V.B 1 (h/V.lam) = 1 from inv_mul_cancel₀ hc.ne'] at k
    exact k.le
  obtain ⟨hδ,hy,hz⟩ := s.nonneg
  rw [div_eq_inv_mul δ]
  apply (s.step hd he H).down (by positivity) (by positivity)
  · refine le_trans (le_of_eq ?_) (V.lam_support (by positivity) (by positivity))
    unfold e d
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (V.lam_support (by positivity) (by positivity))
    unfold e d
    field_simp

lemma iterate (s : State V δ y z) (hh : 0 ≤ h) (n : ℕ) :
    State V (δ / cost V h ^ n)
      (left ((1+h)^n) ((1-h)^n) (δ/V.lam) y z / cost V h ^ n)
      (right ((1+h)^n) ((1-h)^n) (δ/V.lam) y z / cost V h ^ n) := by
  induction n with
  | zero => simpa [left, right] using s
  | succ n ih =>
    have hp := V.lam_pos
    have hc : 0 < cost V h := zero_lt_one.trans_le (V.B_gauge.left _ _)
    convert small ih hh using 1 <;> rw [pow_succ (cost V h)]
    · field_simp
    · unfold left right
      rw [pow_succ (1+h), pow_succ (1-h)]
      field_simp
      ring
    · unfold left right
      rw [pow_succ (1+h), pow_succ (1-h)]
      field_simp
      ring

lemma cost_limit {a : ℝ} (ha : 0 < a) (V : Valuation) :
    Tendsto (fun n : ℕ => cost V (a/n) ^ n) atTop (𝓝 (Real.exp a)) := by
  let u (n : ℕ) := a / n / V.lam
  have hp := V.lam_pos
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [u] using (tendsto_const_div_atTop_nhds_zero_nat a).div_const V.lam
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact show 0 < a/n/V.lam by positivity
  have he : Tendsto (fun n : ℕ => n * (cost V (a/n) - 1)) atTop (𝓝 a) := by
    have h := (V.lam_limit.comp hu).mul_const (a / V.lam)
    rw [mul_div_cancel₀ a hp.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, u, cost]
    field_simp
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto he

end Flow

open Flow

theorem State.flow {V : Valuation} {δ y z d : ℝ} (s : State V δ y z)
    (hd : 0 < d) (hle : d ≤ 1) :
    let v := (1-d^2)/2
    State V (d*δ) ((1-v)*y + v*z + v*δ/V.lam)
      ((1-v)*z + v*y + (1-d)^2*δ/(2*V.lam)) := by
  dsimp only
  rcases hle.eq_or_lt with e | hlt
  · subst d; simpa using s
  have ha := neg_pos.mpr (Real.log_neg hd hlt)
  let a := -Real.log d
  have t : Tendsto (fun n : ℕ => (1+a/n)^n) atTop (𝓝 d⁻¹) := by
    simpa only [a, Real.exp_neg, Real.exp_log hd] using Real.tendsto_one_add_div_pow_exp a
  have u : Tendsto (fun n : ℕ => (1-a/n)^n) atTop (𝓝 d) := by
    simpa only [a, neg_div, sub_neg_eq_add, Real.exp_log hd] using
      Real.tendsto_one_add_div_pow_exp (Real.log d)
  have c : Tendsto (fun n : ℕ => cost V (a/n)^n) atTop (𝓝 d⁻¹) := by
    simpa only [Real.exp_neg, Real.exp_log hd] using cost_limit ha V
  have L := ((t.add u).div_const 2).mul_const y
  have R := ((t.sub u).div_const 2).mul_const (z+δ/V.lam)
  have Z := (((t.sub u).div_const 2).mul_const y).add (((t.add u).div_const 2).mul_const z)
  have M := (((t.add u).div_const 2).sub_const 1).mul_const (δ/V.lam)
  have h := (inv_pos.mpr hd).ne'
  have g := State.limit ((tendsto_const_nhds (x := δ)).div c h)
    ((L.add R).div c h) ((Z.add M).div c h)
    (.of_forall fun n => iterate s (div_nonneg ha.le (Nat.cast_nonneg n)) n)
  have hp := V.lam_pos
  convert g using 1 <;> field_simp <;> ring

end Shannon.Parity
