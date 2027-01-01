module

public import CompleteGraph.Skew
public import CompleteGraph.SkewData

@[expose] public section

/-!
# The limiting coefficient of the column construction

This is a bound on the construction itself. No hypothesis on the
size or finiteness of the sunflower constant is used.
-/

noncomputable section
namespace Shannon.Complete
open Real Filter
open scoped Topology

namespace Trial.Table.Skew

theorem power_limits : Tendsto shortPower atTop (𝓝 1) ∧ Tendsto longPower atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto totalLog atTop atTop := by
    unfold totalLog
    simp only [sub_eq_add_neg]
    exact ((tendsto_atTop_add_const_right _ _ h).const_mul_atTop (by norm_num)
      ).atTop_add_atTop (tendsto_atTop_add_const_right _ _ h)
  have aux (c : ℝ) : Tendsto (fun n => 1 + c / totalLog n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add (hd.const_div_atTop c)
  constructor
  · refine (aux (log u-log v)).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    unfold shortPower
    field_simp
    unfold totalLog
    ring
  · refine (aux (2*(log v-log u))).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    unfold longPower
    field_simp
    unfold totalLog
    ring

theorem tends (P : Profiles) (d : Deck) :
    Tendsto (coefficient P d) atTop (𝓝 (M P d 1 1 / root 1 1)) := by
  obtain ⟨a,b⟩ := power_limits
  have pow (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => x ^ shortPower n) atTop (𝓝 (x^(1:ℝ))) ∧
      Tendsto (fun n => x ^ longPower n) atTop (𝓝 (x^(1:ℝ))) :=
    ⟨tendsto_const_nhds.rpow a (.inl hx.ne'),tendsto_const_nhds.rpow b (.inl hx.ne')⟩
  have f (l : Lane Shape) : 0 < (charge P l.shape l.mark:ℝ) / scale :=
    div_pos (charge_pos _ _ _) scale_pos
  have hm : Tendsto (fun n => M P d (shortPower n) (longPower n)) atTop (𝓝 (M P d 1 1)) := by
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul ((((pow _ (f (d.get i).a)).1).mul
      (pow _ (f (d.get i).b)).1).mul (pow _ (f (d.get i).c)).2)
  have ht : Tendsto (fun n => root (shortPower n) (longPower n)) atTop (𝓝 (root 1 1)) :=
    (((pow u u_pos).1.mul (pow u u_pos).1).mul (pow v v_pos).2).rpow_const
      (.inr (by norm_num))
  exact hm.div ht (root_pos _ _).ne'

theorem price_limit {P : Profiles} {d : Deck} (h : Checked P d) :
    M P d 1 1 / root 1 1 < 41.85273884 := by
  have hx : root 1 1 ^ 3 = u^2*v := by
    have hu := u_pos
    have hv := v_pos
    unfold root
    rw [rpow_one,rpow_one,← sq]
    simpa using rpow_inv_natCast_pow (by positivity : 0 ≤ u^2*v) (by decide : (3:ℕ) ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [div_pow,div_lt_iff₀ (pow_pos (root_pos _ _) _),hx,← mul_assoc]
  exact moment_check h

end Trial.Table.Skew

open Trial.Table.Skew

/-- The complete graphs admit a concrete sequence of cube-root bounds
whose cubed coefficients converge to a number strictly below 41.85273884. -/
theorem cube_construction :
    ∃ f : ℕ → ℝ, (∀ n, 4 ≤ n → k n ^ 3 ≤ f n * n) ∧
      ∃ c : ℝ, c < 41.85273884 ∧ Tendsto f atTop (𝓝 c) :=
  ⟨coefficient profiles tickets, fun _ hn => construction verified hn,
    _,price_limit verified,tends _ _⟩

theorem cube_eventually :
    ∀ᶠ n : ℕ in atTop, k n ^ 3 < 41.85273884 * (n:ℝ) := by
  obtain ⟨f,h,c,hc,ht⟩ := cube_construction
  filter_upwards [eventually_ge_atTop 4,ht.eventually_lt_const hc] with n hn hl
  exact (h n hn).trans_lt (mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr (by omega)))

end Shannon.Complete
