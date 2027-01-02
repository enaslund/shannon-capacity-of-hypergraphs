module

public import Shannon.Mix

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Alphabet Probe Tests intervalIntegral Finset Filter

namespace Probe.Mix
variable [regime : Policy] {V : Prices} {e δ : ℝ} (M : Mix V)

lemma earn_int (P : Probe V) (b : Bool) : Mesh.LocalInt (P.earn b) := by
  intro a t
  exact ⟨P.integ b measurable_id,P.integ b measurable_id⟩

lemma result (b : Bool) (i : ℕ) (hi : i < count b) (h : M.Good δ) :
    (tile b i).prim 0 - i*δ ≤ ∑ j, M.w j * ∫ s in (0:ℝ)..i, (M.p j).earn b s := by
  have hf : ∀ j ∈ Finset.univ, IntervalIntegrable
      (fun s => M.w j * (M.p j).earn b s) volume 0 i :=
    fun j _ => (earn_int _ _ _ _).const_mul _
  have hh : IntervalIntegrable (M.value b) volume 0 i := by
    convert IntervalIntegrable.sum _ hf using 1
    ext s
    simp [value,Finset.sum_apply]
  have hh' := integral_mono_ae_restrict (by positivity : 0 ≤ (i:ℝ))
    ((profile_int b _ _).sub (intervalIntegrable_const (c := δ))) hh
    (ae_restrict_of_ae (cof_ae (h b)))
  change (∫ s in (0:ℝ)..i, profile b s - δ) ≤ (∫ s in (0:ℝ)..i, M.value b s) at hh'
  unfold value at hh'
  rw [integral_sub (profile_int _ _ _) intervalIntegrable_const,Tests.integrate _ _ hi,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,integral_finsetSum hf] at hh'
  simpa only [intervalIntegral.integral_const_mul] using hh'

theorem gain (he : 0 < e) (hs : e ≤ 0.4) (V : Prices) :
    1+0.091*e < 2 * V.val (interval e) := by
  by_contra! hu
  have hx : 0 < shrink e := by unfold shrink; positivity
  have hy : shrink e < 1 := by
    unfold shrink
    rw [div_lt_one (by positivity)]
    linarith
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hy).const_mul (10 : ℝ)
  rw [mul_zero] at lim
  let r := (tile false 6).prim 0 + (tile true 3).prim 0
  have h0 : 2.091 * 3 < r := Tests.total
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds
    (show (0:ℝ) < (r-2.091*3)/9 by linarith))).exists
  have h (m : ℕ) : ∃ M : Mix V, M.Good (10 * shrink e ^ m) := by
    induction m with
    | zero => rw [pow_zero,mul_one]; exact ⟨_, good_first V⟩
    | succ m ih =>
      obtain ⟨M,hm⟩ := ih
      rw [pow_succ,← mul_assoc]
      exact M.improve he hs hu hm (by positivity)
  obtain ⟨M,hm⟩ := h n
  have hsum := add_le_add (M.result false 6 (by decide) hm) (M.result true 3 (by decide) hm)
  rw [← Finset.sum_add_distrib] at hsum
  have ub (P : Probe V) : (∫ s in (0:ℝ)..(6:ℕ), P.earn false s) +
      (∫ s in (0:ℝ)..(3:ℕ), P.earn true s) ≤ 2.091*3 := by
    have hl := (P.quotient he (by linarith) 3 0).trans hu
    have hl' : J 3 0 P.earn ≤ 2.091 := by nlinarith
    unfold J at hl'
    simp only [add_zero] at hl'
    rw [integral_comp_mul_left (P.earn false) (by norm_num),
      integral_comp_mul_left (P.earn true) (by norm_num),smul_eq_mul,smul_eq_mul] at hl'
    norm_num at hl' ⊢
    linarith
  have ht := hsum.trans (sum_le_sum (g := fun i => M.w i * (2.091*3)) (fun j _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ub (M.p j)) (M.nonneg j)))
  rw [← sum_mul,M.total] at ht
  push_cast at ht
  unfold r at hn
  linarith

end Probe.Mix

/-- The interval lower bound is unconditional on the torus. -/
theorem torus_interval [regime : Policy] {e : ℝ} (he : 0 < e) (hs : e ≤ 0.4) :
    (1 + 0.091*e) / 2 < (interval e).cost := by
  obtain ⟨V,h⟩ := Prices.exists_at (interval e)
  rw [← h]
  linarith [Probe.Mix.gain he hs V]

end
end Shannon
