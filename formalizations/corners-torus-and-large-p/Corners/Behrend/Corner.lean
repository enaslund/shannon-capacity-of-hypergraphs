module

public import Corners.Behrend.Dimension
public import Corners.Behrend.Sampling
public import Corners.Ball.Limit

/-! # The grid exponent obtained from the full corner-lifting constant -/

@[expose] public section
noncomputable section
namespace Corners.Behrend
open MeasureTheory Real Filter Topology

/-- A small slack in the exponent absorbs the linear height loss. -/
lemma power {a ε : ℝ} (ha : 0 < a) (hc : a < cLift) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → (N:ℝ)^2 / minR N ≤
      C * (2:ℝ)^((2 * rate a + ε) * root N) := by
  obtain ⟨d,q,S,hd,hq,hS,h,hm⟩ := exists_steps ha hc
  have hu := hc.trans_le lift_le_one
  let b := rate a
  have hb : 0 < b := rate_pos ha hu
  let c := 2/(ε * log 2 * b) + 2*d
  have hC : 0 < c := by unfold c; positivity
  refine ⟨4*(1+16*c)/a^(2*d),by positivity,?_⟩
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨k,hk,h₁,h₂⟩ := multiple hd hb hn
  let n := k*d
  let B := (2:ℝ)^(b * root N)
  let E := (2:ℝ)^(ε * root N)
  have hp := root_pos hn
  have hB : 1 ≤ B := one_le_rpow (by norm_num) (by positivity)
  have hE : 1 ≤ E := one_le_rpow (by norm_num) (by positivity)
  have hpB : 0 < B := by linarith
  have hpE : 0 < E := by linarith
  have t := transfer (N := N) hd hq hS h k (by omega)
  have j : a^(2*d) / B ≤ volume.real S ^ k := by
    apply (retention ha hu h₂).trans
    rw [Nat.mul_comm k d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm.le _
  have u : 1+16*↑n*(N:ℝ)^(2/(n:ℝ)) ≤ (1+16*c)*E*B := by
    have l : (n:ℝ) ≤ c*E := dimension hb hn he h₂
    have p : (N:ℝ)^(2/(n:ℝ)) ≤ B := price hn hb h₁
    nlinarith only [one_le_mul_of_one_le_of_one_le hE hB,
      mul_le_mul l p (by positivity) (by positivity)]
  have m : (N:ℝ)^2 * (a^(2*d) / B) ≤ ((1+16*c)*E*B) * (4 * minR N) :=
    (mul_le_mul_of_nonneg_left j (sq_nonneg _)).trans (t.trans (mul_le_mul_of_nonneg_right u (by positivity)))
  have v := minR_pos N
  rw [show (2:ℝ)^((2 * rate a + ε) * root N) = B^2 * E by
    rw [add_mul,Real.rpow_add (by norm_num),
      show 2 * rate a * root N = b * root N * ↑(2:ℕ) by unfold b; push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]]
  field_simp at m ⊢
  linarith only [m]

def cost (N : ℕ) := logb 2 ((N:ℝ)^2 / minR N) / root N

lemma upper_eventually {a ε : ℝ} (ha : 0 < a) (hc : a < cLift) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, cost N ≤ 2 * rate a + ε := by
  obtain ⟨C,hC,t⟩ := power ha hc (half_pos he)
  have h : Tendsto (fun N : ℕ => root N) atTop atTop :=
    tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,h.eventually (eventually_ge_atTop (logb 2 C/(ε/2)))] with N hn u
  have : NeZero N := ⟨by omega⟩
  have v := minR_pos N
  have l := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) (t N hn)
  rw [logb_mul hC.ne' (by positivity),logb_rpow (by norm_num) (by norm_num)] at l
  apply (div_le_iff₀ (root_pos (show 1 < (N:ℝ) by exact_mod_cast hn))).mpr
  linarith only [l,(div_le_iff₀ (half_pos he)).mp u]

lemma upper {a : ℝ} (ha : 0 < a) (hc : a < cLift) :
    limsup cost atTop ≤ 2 * rate a := by
  have lo : IsBoundedUnder (· ≥ ·) atTop cost := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    have h := minR_pos N
    exact div_nonneg (logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr
      (by exact_mod_cast minR_le N))) (sqrt_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  exact limsup_le_of_le lo.isCoboundedUnder_le (upper_eventually ha hc he)

theorem exponent : limsup cost atTop ≤ 2 * rate cLift := by
  have hp : 0 < cLift := beta_pos.trans_le (sum_exact ▸ sum_le_lift)
  have h : ContinuousAt (fun a => 2 * rate a) cLift := by
    unfold rate
    exact continuousAt_const.mul (ContinuousAt.sqrt (continuousAt_const.mul
      ((Real.continuousAt_logb (by positivity : (1:ℝ)/cLift ≠ 0)).comp
        (continuousAt_const.div continuousAt_id hp.ne'))))
  apply ge_of_tendsto (h.continuousWithinAt (s := Set.Iio cLift)).tendsto
  filter_upwards [Ioo_mem_nhdsLT hp] with a ha
  exact upper ha.1 ha.2

theorem exponent_eventually :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cost N ≤ 2 * rate cLift + ε := by
  intro ε he
  have hp : 0 < cLift := beta_pos.trans_le (sum_exact ▸ sum_le_lift)
  have h : ContinuousAt (fun a => 2 * rate a) cLift := by
    unfold rate
    exact continuousAt_const.mul (ContinuousAt.sqrt (continuousAt_const.mul
      ((Real.continuousAt_logb (by positivity : (1:ℝ)/cLift ≠ 0)).comp
        (continuousAt_const.div continuousAt_id hp.ne'))))
  have ht := (h.continuousWithinAt (s := Set.Iio cLift)).tendsto
  have hm : ∀ᶠ a in 𝓝[<] cLift, 2 * rate a < 2 * rate cLift + ε / 2 :=
    ht.eventually (Iio_mem_nhds (by linarith))
  have h1 : ∀ᶠ a in 𝓝[<] cLift, a ∈ Set.Ioo 0 cLift := Ioo_mem_nhdsLT hp
  obtain ⟨a, ⟨ha0, hac⟩, hae⟩ := (h1.and hm).exists
  filter_upwards [upper_eventually ha0 hac (half_pos he)] with N hN
  linarith only [hN, hae]

end Corners.Behrend
