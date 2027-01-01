module

public import Shannon.Trim
public import TorusNote.Statement

@[expose] public section

/-!
## Lifting and the spherical layer

We use Shannon's torus and its Haar probability measure throughout.
The convention for fractional parts is the interval [0,1).
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory

variable {d q : ℕ} {S : Set (Torus d)}

lemma rate_nonneg (S : Set (Torus d)) : 0 ≤ rate S :=
  Real.rpow_nonneg measureReal_nonneg _

lemma rate_pow (hd : 0 < d) (S : Set (Torus d)) : rate S ^ d = volume.real S :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'

/-- The half-interval realizes the classical base. -/
theorem half_le_cT : (1 : ℝ) / 2 ≤ cT := by
  have h := (half_lifts 1 1).rate one_pos one_pos (halfBox_measurable _ _)
  simpa [halfBox_volume one_pos] using h

lemma cT_pos : 0 < cT := lt_of_lt_of_le (by norm_num) half_le_cT

/-- The degenerate progression (x,y,x) matters even when q is even. -/
lemma doubled_fibre (h : Lifts q S) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (e : x+x = y+y) : q • x = q • y := by
  funext i
  have hi : frac (q • x i) = frac (q • y i) := by linarith [h hx hy hx e i]
  simpa using congrArg (fun a : ℝ => (a : UnitAddCircle)) hi

theorem odd_multiplier (hq : Odd q) (hS : MeasurableSet S) (h : Lifts q S) :
    volume.real S ≤ (1/2 : ℝ)^d := by
  obtain ⟨t,s,hs,hn⟩ := sample_grid 2 hS
  have hc : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply grid_cancel (Nat.coprime_two_right.mpr hq) t
    apply doubled_fibre h (hs x hx) (hs y hy)
    apply grid_ap
    funext i
    simp only [Pi.add_apply, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hn.trans (by exact_mod_cast hc)

lemma energy_identity (h : Lifts q S) {x y z} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (he : x + z = y + y) :
    energy q x + energy q z - 2 * energy q y =
      2 * ∑ i, (frac (q • x i) - frac (q • y i)) ^ 2 := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show frac (q • z i) = 2 * frac (q • y i) - frac (q • x i) by
    linarith [h hx hy hz he i]]
  ring

theorem energy_bound (h : Lifts q S) {x y z} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (he : x + z = y + y) :
    2 * ‖q • (x-y)‖ ^ 2 ≤ energy q x + energy q z - 2 * energy q y := by
  let B := (energy q x + energy q z - 2 * energy q y) / 2
  have hb : 0 ≤ B := by
    unfold B
    rw [energy_identity h hx hy hz he]
    positivity
  have hn : ‖q • (x-y)‖ ≤ Real.sqrt B := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi := norm_coe_le (frac (q • x i) - frac (q • y i))
    rw [AddCircle.coe_sub,coe_frac,coe_frac,← smul_sub] at hi
    refine hi.trans (Real.le_sqrt_of_sq_le ?_)
    rw [sq_abs]
    unfold B
    linarith [h.energy_defect hx hy hz he i]
  have hh := (Real.le_sqrt (norm_nonneg _) hb).mp hn
  unfold B at hh
  linarith

/-- Work in exactly kd dimensions, retaining the finite denominator. -/
theorem layer (hd : 0 < d) (hS : MeasurableSet S) (h : Lifts q S)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ P ⊆ tensor k S, MeasurableSet P ∧
      rate S ^ (k*d) / (1 + (↑(k*d) : ℝ) / η^2) ≤ volume.real P ∧ SmallSteps q η P := by
  obtain ⟨P,hP,hm,hb,hs⟩ := (h.tensor k).shell (tensor_measurable k hS) hη
  refine ⟨P,hP,hm,?_,hs⟩
  rw [div_le_iff₀ (by positivity), mul_comm (volume.real P),
    show rate S ^ (k*d) = volume.real (tensor k S) by
      rw [tensor_volume k hS, Nat.mul_comm, pow_mul, rate_pow hd]]
  exact hb

end TorusNote
