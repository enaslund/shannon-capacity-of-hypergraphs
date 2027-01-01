module

public import Shannon.Slice
public import Shannon.Torus

@[expose] public section

/-!
# Normalized Ellenberg–Gijswijt bounds and their limit

Writing s = exp(-3z/(p-1)) makes the objective a Riemann sum. The two
elementary exponential inequalities below give a bound uniform in z on
the lower side, so no interchange of infimum and limit is needed.
-/

namespace Shannon
open Finset Real Filter Topology

noncomputable def Jterm (p : ℕ) (z : ℝ) : ℝ :=
  exp z * (∑ i : Fin p, exp (-3 * z / (p - 1 : ℝ)) ^ i.val) / p

noncomputable def J (p : ℕ) : ℝ := ⨅ z : Set.Ioi (0 : ℝ), Jterm p z

noncomputable def JlimitTerm (z : ℝ) : ℝ := (exp z - exp (-2 * z)) / (3 * z)

noncomputable def Jinf : ℝ := ⨅ z : Set.Ioi (0 : ℝ), JlimitTerm z

variable {p : ℕ}

theorem J_le (p : ℕ) {z : ℝ} (hz : 0 < z) : J p ≤ Jterm p z :=
  ciInf_le (f := fun z : Set.Ioi (0 : ℝ) => Jterm p z)
    ⟨0, by rintro _ ⟨x, rfl⟩; unfold Jterm; positivity⟩ ⟨z, hz⟩

theorem Jinf_le {z : ℝ} (hz : 0 < z) : Jinf ≤ JlimitTerm z := by
  refine ciInf_le (f := fun z : Set.Ioi (0 : ℝ) => JlimitTerm z) ⟨0, ?_⟩ ⟨z, hz⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  change 0 < x at hx
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by dsimp; linarith))) (by dsimp; positivity)

theorem prime_upper (p : ℕ) [Fact p.Prime] : capacity (P p) / p ≤ J p := by
  apply le_ciInf
  exact fun z => div_le_div_of_nonneg_right (PolynomialBound.capacity_bound z.property)
    (Nat.cast_nonneg p)

theorem J_formula (hp : 1 < p) :
    J p = ⨅ s : Set.Ioo (0 : ℝ) 1,
      (1 - (s.val ^ p)) / (p * (1 - s.val) * s.val ^ (((p : ℝ) - 1) / 3)) := by
  let K (s : ℝ) := (1 - s ^ p) / (p * (1 - s) * s ^ (((p : ℝ) - 1) / 3))
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have he (z : ℝ) (hz : 0 < z) : Jterm p z = K (exp (-3 * z / (p - 1 : ℝ))) := by
    let u := -3 * z / (p - 1 : ℝ)
    have hu : exp u < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) ht)
    have hw : exp u ^ (((p : ℝ) - 1) / 3) = exp (-z) := by
      rw [rpow_def_of_pos (exp_pos _), log_exp]
      congr 1
      dsimp [u]
      field_simp
    change exp z * (∑ i : Fin p, exp u ^ i.val) / p = K (exp u)
    unfold K
    rw [hw, exp_neg, Fin.sum_univ_eq_sum_range (fun i => exp u ^ i),
      ← mul_neg_geom_sum]
    have hne := (sub_pos.mpr hu).ne'
    field_simp
  have hr : Set.range (fun z : Set.Ioi (0 : ℝ) => Jterm p z) =
      Set.range (fun s : Set.Ioo (0 : ℝ) 1 => K s) := by
    ext a
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      change 0 < z at hz
      exact ⟨⟨_, exp_pos _, exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by nlinarith) ht)⟩, (he z hz).symm⟩
    · rintro ⟨⟨s, h0, h1⟩, rfl⟩
      let z := - log s * ((p : ℝ) - 1) / 3
      have hz : 0 < z := div_pos (mul_pos (neg_pos.mpr (log_neg h0 h1)) ht) (by norm_num)
      refine ⟨⟨z, hz⟩, (he z hz).trans (congrArg K ?_)⟩
      change exp _ = s
      rw [show -3 * z / ((p : ℝ) - 1) = log s by dsimp [z]; field_simp, exp_log h0]
  exact congrArg sInf hr

private theorem sandwich (hp : 1 < p) {z : ℝ} (hz : 0 < z) :
    (1 - 1 / (p : ℝ)) * JlimitTerm z ≤ Jterm p z ∧
      Jterm p z ≤ (1 - 1 / (p : ℝ)) * JlimitTerm z + exp z / p := by
  let u := 3 * z / (p - 1 : ℝ)
  let r := exp (-u)
  let S := ∑ i ∈ range (p - 1), r ^ i
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have hu : 0 < u := by unfold u; positivity
  have hr : 0 < r := exp_pos _
  have hs : 0 ≤ S := sum_nonneg fun _ _ => pow_nonneg hr.le _
  have he : exp z * (1 - r) * S = exp z - exp (-2 * z) := by
    rw [mul_assoc, show (1 - r) * S = 1 - r ^ (p - 1) from mul_neg_geom_sum r _,
      mul_sub, mul_one]
    congr 1
    unfold r u
    rw [← exp_nat_mul, ← exp_add, Nat.cast_sub hp.le, Nat.cast_one]
    congr 1
    field_simp
    ring
  have hl : 1 - r ≤ u := by unfold r; linarith [add_one_le_exp (-u)]
  have hh : r * u ≤ 1 - r := by
    have h : exp u * r = 1 := by unfold r; rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp u) hr.le]
  have hx : Jterm p z = exp z * (∑ i ∈ range p, r ^ i) / p := by
    unfold Jterm
    rw [Fin.sum_univ_eq_sum_range (fun i => exp (-3 * z / (p - 1 : ℝ)) ^ i)]
    simp [u, r, neg_div]
  have hy : (1 - 1 / (p : ℝ)) * JlimitTerm z = exp z * ((1 - r) * S / u) / p := by
    unfold JlimitTerm
    rw [← he]
    dsimp [u]
    field_simp
  rw [hx, hy, ← add_div]
  have hsum : ∑ i ∈ range p, r ^ i = S + r ^ (p - 1) ∧
      ∑ i ∈ range p, r ^ i = 1 + r * S := by
    have h := sum_range_succ (fun i => r ^ i) (p - 1)
    have h' := sum_range_succ' (fun i => r ^ i) (p - 1)
    rw [Nat.sub_add_cancel hp.le] at h h'
    exact ⟨h, by simpa [S, pow_succ', mul_sum, add_comm] using h'⟩
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos z).le
    rw [hsum.1]
    exact le_trans ((div_le_iff₀ hu).mpr (by nlinarith [mul_le_mul_of_nonneg_right hl hs]))
      (le_add_of_nonneg_right (by positivity))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hsum.2, mul_add, mul_one, add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hh hs])) (exp_pos z).le) _


theorem J_tendsto : Tendsto J atTop (𝓝 Jinf) := by
  have ht (x : ℝ) : Tendsto (fun p : ℕ => (1 - 1 / (p : ℝ)) * x) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).mul_const x
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 1, (ht Jinf).eventually (lt_mem_nhds ha)] with p hp h
    refine lt_of_lt_of_le h (le_ciInf fun z => ?_)
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    exact le_trans (mul_le_mul_of_nonneg_left (Jinf_le z.property)
      (sub_nonneg.mpr ((div_le_self (by norm_num) hp'.le)))) (sandwich hp z.property).1
  · obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (f :=
      fun z : Set.Ioi (0 : ℝ) => JlimitTerm z) hb
    have h := (ht (JlimitTerm z)).add (tendsto_const_div_atTop_nhds_zero_nat (exp z))
    rw [add_zero] at h
    filter_upwards [eventually_gt_atTop 1, h.eventually (gt_mem_nhds hz)] with p hp h'
    exact ((J_le p z.property).trans (sandwich hp z.property).2).trans_lt h'

open MeasureTheory

theorem Reducible.upper {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) : volume.real E ^ (d⁻¹ : ℝ) ≤ Jinf := by
  by_contra! hh
  obtain ⟨n, hn⟩ := eventually_atTop.mp (J_tendsto.eventually (gt_mem_nhds hh))
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (n + 3)
  have : Fact q.Prime := ⟨hprime⟩
  exact (hn q (by omega)).not_ge ((h.transfer
    (hprime.odd_of_ne_two (by omega)) hd hE).trans (prime_upper q))

end Shannon
