module

public import Shannon.Fixed.Entropy

@[expose] public section

/-! # Varying the distribution toward a single triple

We exponentiate before taking the one-sided limit. This avoids
differentiating at the boundary of the probability simplex and
also shows that every digit has positive marginal probability.
-/

namespace Shannon.Dyad
open Finset Real Filter Topology
noncomputable section

variable {m : ℕ}

lemma log_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b) :
    a * log b - a * log a ≤ b - a := by
  rcases ha.eq_or_lt with e|e
  · simpa [← e]
  have t := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (h e) e)) e.le
  rw [log_div (h e).ne' e.ne',sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at t
  linarith

lemma log_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) :
    a * log b - a * log a < b - a := by
  have h := log_lt_sub_one_of_pos (div_pos hb ha) (div_ne_one_of_ne hn.symm)
  have t := mul_lt_mul_of_pos_right h ha
  rw [log_div hb.ne' ha.ne',sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne'] at t
  linarith

namespace Peak
variable (P : Peak m)

lemma variation {ν : Triple m → ℝ} (hv : ν ∈ simplex (Triple m)) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let u := fun i => (1-t)*P.p i + t*marginal ν i
    ∑ i, P.p i * log (u i) ≤ ∑ i, marginal ν i * log (u i) := by
  intro u
  have ht' := sub_pos.mpr ht.2
  let ξ := (1-t) • P.μ + t • ν
  have hs : ξ ∈ simplex (Triple m) := by
    constructor
    · intro e
      exact add_nonneg (mul_nonneg ht'.le (P.prob.1 e)) (mul_nonneg ht.1.le (hv.1 e))
    simp only [ξ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      P.prob.2,hv.2,mul_one,sub_add_cancel]
  have he : marginal ξ = u := funext (marginal_mix P.μ ν (1-t) t)
  have hm := P.maximal ξ hs
  rw [he,entropy_eq,entropy_eq,neg_le_neg_iff] at hm
  change ∑ i, P.p i * log (P.p i) ≤ _ at hm
  have hu : u ∈ simplex (Fin m) := he ▸ marginal_mem hs
  have h := sum_le_sum (s := univ) (fun i _ => log_term (P.nonneg i) (hu.1 i)
    (fun hi => add_pos_of_pos_of_nonneg (mul_pos ht' hi)
      (mul_nonneg ht.1.le ((marginal_mem hv).1 i))))
  rw [sum_sub_distrib,sum_sub_distrib,hu.2,P.total] at h
  apply le_of_mul_le_mul_left _ ht.1
  apply sub_nonpos.mp
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  have eq : ∑ i, (t * (P.p i * log (u i)) - t * (marginal ν i * log (u i))) =
      ∑ i, (P.p i * log (u i) - u i * log (u i)) := by
    refine sum_congr rfl fun i _ => ?_
    unfold u; ring
  rw [eq,sum_sub_distrib]
  exact sub_nonpos.mpr ((sub_nonpos.mp (by simpa using h)).trans hm)

def W (i : Fin m) := P.K * P.p i

theorem weight (e : Triple m) : 1 ≤ P.W e.a * P.W e.b * P.W e.c := by
  let ν : Triple m → ℝ := Pi.single e (1:ℝ)
  let u (t : ℝ) (i : Fin m) := (1-t)*P.p i + t*marginal ν i
  have hu (i) : Continuous (fun t => u t i) := by unfold u; fun_prop
  have hu₀ (i) : u 0 i = P.p i := by simp [u]
  have hl : ContinuousAt (fun t => ∑ i, P.p i * log (u t i)) 0 := by
    refine tendsto_finsetSum (f := fun i t => P.p i * log (u t i)) _ ?_
    intro i _
    by_cases h : P.p i = 0
    · simp [h]
    exact (continuousAt_const.mul ((hu i).continuousAt.log (by rw [hu₀]; exact h))).tendsto
  have hr : ContinuousAt (fun t => u t e.a * u t e.b * u t e.c) 0 :=
    ((hu _).mul (hu _)).continuousAt.mul (hu _).continuousAt
  have h : exp (3 * ∑ i, P.p i * log (u 0 i)) ≤ u 0 e.a * u 0 e.b * u 0 e.c := by
    refine le_of_tendsto_of_tendsto (((continuousAt_const (y := (3:ℝ))).mul hl).rexp.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) (hr.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    have hp i (hi : i = e.a ∨ i = e.b ∨ i = e.c) : 0 < u t i := by
      apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr ht.2).le (P.nonneg _))
      apply mul_pos ht.1
      simp only [ν,marginal,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
        mem_univ,ite_true,Triple.avg]
      rcases hi with rfl|rfl|rfl <;> simp only [↓reduceIte] <;> split_ifs <;> norm_num
    have a := hp e.a (.inl rfl)
    have b := hp e.b (.inr (.inl rfl))
    have c := hp e.c (.inr (.inr rfl))
    have g := P.variation (simplex_point e) ht
    change (∑ i, P.p i * log (u t i)) ≤ ∑ i, marginal ν i * log (u t i) at g
    rw [show (∑ i, marginal ν i * log (u t i)) = e.avg (fun i => log (u t i))
      from point _ _] at g
    unfold Triple.avg at g
    change exp (3 * ∑ i, P.p i * log (u t i)) ≤ u t e.a * u t e.b * u t e.c
    rw [← exp_log (mul_pos (mul_pos a b) c),exp_le_exp,
      log_mul (mul_pos a b).ne' c.ne',log_mul a.ne' b.ne']
    linarith
  simp only [hu₀,P.sum_log,mul_neg,exp_neg] at h
  rw [inv_le_iff_one_le_mul₀ (exp_pos _) ] at h
  rw [show 3*P.H = P.H + P.H + P.H by ring,exp_add,exp_add] at h
  unfold W K
  convert h using 1
  ring

lemma pos (i) : 0 < P.p i := by
  refine (P.nonneg i).lt_of_ne fun e => ?_
  have h := P.weight (Triple.first i)
  rw [W,show (Triple.first i).a = i from rfl,← e] at h
  norm_num at h

end Peak
end
end Shannon.Dyad
